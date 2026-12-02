/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS002G012082P04U : Rat := ((2064817082237876138251 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082P04LogArgument : Rat := ((4304851760723466988133926864313208865339001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082P04AtanArgument : Rat := ((2064817082237876138251 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082P04U_exact : q11EdgeS002G012082X - pinnedEdge 4 = q11EdgeS002G012082P04U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (24 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (2064817082237876138251 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 4) = N3.frac (2064817082237876138251) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P04U = N3.frac (2064817082237876138251) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2064817082237876138251 : Int) * 1256312950191206245000 = (2064817082237876138251 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 4) = q11EdgeS002G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P04LogArgument_exact : q11EdgeS002G012082P04U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P04LogArgument := by
  have hBridge1 : q11EdgeS002G012082P04U = N3.frac (2064817082237876138251) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2064817082237876138251 : Int) * (2064817082237876138251 : Int) * (1578322228818132263465305328127000025000000 : Int) = (4263469583101336151378301864313208865339001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082P04U * q11EdgeS002G012082P04U) = N3.frac (4263469583101336151378301864313208865339001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04U ^ 2) = (q11EdgeS002G012082P04U * q11EdgeS002G012082P04U) := pow_two q11EdgeS002G012082P04U
  have hBridge8 : (q11EdgeS002G012082P04U ^ 2) = N3.frac (4263469583101336151378301864313208865339001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4263469583101336151378301864313208865339001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P04U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P04LogArgument = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 = (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P04U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P04AtanArgument_exact : q11EdgeS002G012082P04U / q11EdgeS002G012082Y = q11EdgeS002G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P04U = N3.frac (2064817082237876138251) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2064817082237876138251 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (2064817082237876138251 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P04U / q11EdgeS002G012082Y) = N3.frac (2064817082237876138251) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P04AtanArgument = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2064817082237876138251 : Int) * 203426098675000000000 = (2064817082237876138251 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P04U / q11EdgeS002G012082Y) = q11EdgeS002G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P04LogK : Int := 2
def q11EdgeS002G012082P04LogDown : Rat := ((374862819545 : Rat) / 549755813888)
def q11EdgeS002G012082P04LogUp : Rat := ((749725639091 : Rat) / 1099511627776)
def q11EdgeS002G012082P04LogY : Rat := ((-174892994343 : Rat) / 924618633433)
theorem q11EdgeS002G012082P04LogK_exact : logRed q11EdgeS002G012082P04LogArgument = q11EdgeS002G012082P04LogK := by
  have hBridge1 : q11EdgeS002G012082P04LogArgument = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-225252778628662156644344079908517769338999 : Int) * 4304851760723466988133926864313208865339001 + (614373797050022028584626914360115279933993 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P04LogArgument.num = (4304851760723466988133926864313208865339001 : Int) ∧ q11EdgeS002G012082P04LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-225252778628662156644344079908517769338999) (614373797050022028584626914360115279933993) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4304851760723466988133926864313208865339001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4304851760723466988133926864313208865339001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4304851760723466988133926864313208865339001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3156644457636264526930610656254000050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4304851760723466988133926864313208865339001 : Int) * 1 * (3156644457636264526930610656254000050000000 : Int) = (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (4304851760723466988133926864313208865339001) (3156644457636264526930610656254000050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (3156644457636264526930610656254000050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3156644457636264526930610656254000049999999 rfl
  have hInt41 : (4 : Int) * 3156644457636264526930610656254000050000000 < (4304851760723466988133926864313208865339001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287977451625342856679337967923626396017002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4304851760723466988133926864313208865339001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G012082P04LogDown_exact : rdn (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK) = q11EdgeS002G012082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogArgument = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4304851760723466988133926864313208865339001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK) = N3.frac (4304851760723466988133926864313208865339001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749725639090 : Int) * 6313288915272529053861221312508000100000000 ≤ (4304851760723466988133926864313208865339001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4929145098636822583962778116475066567691776 rfl
  have hInt18 : (4304851760723466988133926864313208865339001 : Int) * 1099511627776 < ((749725639090 : Int)+1) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384143816635706469898443196032933532308223 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK)) = N3.frac (749725639090) 1099511627776 := root129_rdn_cert (749725639090 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P04LogDown = N3.frac (374862819545) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749725639090 : Int) * 549755813888 = (374862819545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK)) = q11EdgeS002G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P04LogUp_exact : rup (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK) = q11EdgeS002G012082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogArgument = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := rfl
  have hInt10 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6313288915272529053861221312508000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4304851760723466988133926864313208865339001 : Int) * 1 * (6313288915272529053861221312508000100000000 : Int) = (4304851760723466988133926864313208865339001 : Int) * 1578322228818132263465305328127000025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK) = N3.frac (4304851760723466988133926864313208865339001) (6313288915272529053861221312508000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6313288915272529053861221312508000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749725639091 : Int)-1) * 6313288915272529053861221312508000100000000 < (4304851760723466988133926864313208865339001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4929145098636822583962778116475066567691775 rfl
  have hInt18 : (4304851760723466988133926864313208865339001 : Int) * 1099511627776 ≤ (749725639091 : Int) * 6313288915272529053861221312508000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384143816635706469898443196032933532308224 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK)) = N3.frac (749725639091) 1099511627776 := root129_rup_cert (749725639091 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P04LogUp = N3.frac (749725639091) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749725639091 : Int) * 1099511627776 = (749725639091 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P04LogArgument / pow2z q11EdgeS002G012082P04LogK)) = q11EdgeS002G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P04LogY_exact : logCoordinate q11EdgeS002G012082P04LogDown = q11EdgeS002G012082P04LogY := by
  have hBridge1 : q11EdgeS002G012082P04LogDown = N3.frac (374862819545) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374862819545 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-174892994343 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P04LogDown - (1 : Rat)) = N3.frac (-174892994343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374862819545 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (924618633433 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P04LogDown + (1 : Rat)) = N3.frac (924618633433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-174892994343 : Int) * 549755813888 * (924618633433 : Int) = (-174892994343 : Int) * 549755813888 * (924618633433 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P04LogDown - (1 : Rat)) / (q11EdgeS002G012082P04LogDown + (1 : Rat))) = N3.frac (-174892994343) (924618633433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P04LogDown = ((q11EdgeS002G012082P04LogDown - (1 : Rat)) / (q11EdgeS002G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P04LogDown = N3.frac (-174892994343) (924618633433) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt23 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-174892994343 : Int) * 924618633433 = (-174892994343 : Int) * 924618633433 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P04LogDown = q11EdgeS002G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P04LogH0 : Rat := ((177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028 : Rat) / 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865)
def q11EdgeS002G012082P04LogH1 : Rat := ((210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161 : Rat) / 616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355)
def q11EdgeS002G012082P04LogH2 : Rat := ((49378259765565201878680736117354249768587175080515715674407046077205197408 : Rat) / 240567290911830461979359851758673730902222957397388997038263926602203690065)
def q11EdgeS002G012082P04LogH3 : Rat := ((8270039225776337370034111179509659222531455805271 : Rat) / 56278341506299160849866730376795951037988880102317)
def q11EdgeS002G012082P04LogH4 : Rat := ((9679403825438938349035220 : Rat) / 84637042111859334111183411)
def q11EdgeS002G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P04LogP1 : Rat := ((30587559470260630001649 : Rat) / 854919617291508425365489)
def q11EdgeS002G012082P04LogP2 : Rat := ((935598794346730752250277899129819557742719201 : Rat) / 730887552029859231816451043854492870623232209121)
def q11EdgeS002G012082P04LogP3 : Rat := ((28617683762384771799846602411496765912135435647097940826074373962449 : Rat) / 624850106264494706439895718853698002343436252980231161138347861304425169)
def q11EdgeS002G012082P04LogP4 : Rat := ((875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401 : Rat) / 534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641)
def q11EdgeS002G012082P04LogP5 : Rat := ((26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249 : Rat) / 456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449)
def q11EdgeS002G012082P04LogP6 : Rat := ((818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601 : Rat) / 390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561)
theorem q11EdgeS002G012082P04LogH6_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 6 0 = q11EdgeS002G012082P04LogH6 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P04LogH5_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 5 1 = q11EdgeS002G012082P04LogH5 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 854919617291508425365489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH6)) = q11EdgeS002G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 5 0 q11EdgeS002G012082P04LogH6 q11EdgeS002G012082P04LogH5 q11EdgeS002G012082P04LogH6_exact hBridge32
theorem q11EdgeS002G012082P04LogH4_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 4 2 = q11EdgeS002G012082P04LogH4 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH4 = N3.frac (9679403825438938349035220) (84637042111859334111183411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9404115790206592679020379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (1 : Int) * (9404115790206592679020379 : Int) = (30587559470260630001649 : Int) * 854919617291508425365489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH5) = N3.frac (30587559470260630001649) (9404115790206592679020379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9404115790206592679020379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84637042111859334111183411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9404115790206592679020379 + (30587559470260630001649 : Int) * 9) * (84637042111859334111183411 : Int) = (9679403825438938349035220 : Int) * 9 * 9404115790206592679020379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH5)) = N3.frac (9679403825438938349035220) (84637042111859334111183411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84637042111859334111183411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84637042111859334111183411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9679403825438938349035220 : Int) * 84637042111859334111183411 = (9679403825438938349035220 : Int) * 84637042111859334111183411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH5)) = q11EdgeS002G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 4 1 q11EdgeS002G012082P04LogH5 q11EdgeS002G012082P04LogH4 q11EdgeS002G012082P04LogH5_exact hBridge32
theorem q11EdgeS002G012082P04LogH3_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 3 3 = q11EdgeS002G012082P04LogH3 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH3 = N3.frac (8270039225776337370034111179509659222531455805271) (56278341506299160849866730376795951037988880102317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH4 = N3.frac (9679403825438938349035220) (84637042111859334111183411) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84637042111859334111183411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8039763072328451549980961482399421576855554300331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (9679403825438938349035220 : Int) * (8039763072328451549980961482399421576855554300331 : Int) = (32896593349697974293307099587176806525128786420 : Int) * 854919617291508425365489 * 84637042111859334111183411 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH4) = N3.frac (32896593349697974293307099587176806525128786420) (8039763072328451549980961482399421576855554300331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8039763072328451549980961482399421576855554300331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56278341506299160849866730376795951037988880102317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8039763072328451549980961482399421576855554300331 + (32896593349697974293307099587176806525128786420 : Int) * 7) * (56278341506299160849866730376795951037988880102317 : Int) = (8270039225776337370034111179509659222531455805271 : Int) * 7 * 8039763072328451549980961482399421576855554300331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH4)) = N3.frac (8270039225776337370034111179509659222531455805271) (56278341506299160849866730376795951037988880102317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56278341506299160849866730376795951037988880102317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56278341506299160849866730376795951037988880102317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8270039225776337370034111179509659222531455805271 : Int) * 56278341506299160849866730376795951037988880102317 = (8270039225776337370034111179509659222531455805271 : Int) * 56278341506299160849866730376795951037988880102317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH4)) = q11EdgeS002G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 3 2 q11EdgeS002G012082P04LogH4 q11EdgeS002G012082P04LogH3 q11EdgeS002G012082P04LogH4_exact hBridge32
theorem q11EdgeS002G012082P04LogH2_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 2 4 = q11EdgeS002G012082P04LogH2 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH2 = N3.frac (49378259765565201878680736117354249768587175080515715674407046077205197408) (240567290911830461979359851758673730902222957397388997038263926602203690065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH3 = N3.frac (8270039225776337370034111179509659222531455805271) (56278341506299160849866730376795951037988880102317) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56278341506299160849866730376795951037988880102317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48113458182366092395871970351734746180444591479477799407652785320440738013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (8270039225776337370034111179509659222531455805271 : Int) * (48113458182366092395871970351734746180444591479477799407652785320440738013 : Int) = (252960316639821896561753153123900717628516720207583253350852151352891879 : Int) * 854919617291508425365489 * 56278341506299160849866730376795951037988880102317 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH3) = N3.frac (252960316639821896561753153123900717628516720207583253350852151352891879) (48113458182366092395871970351734746180444591479477799407652785320440738013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48113458182366092395871970351734746180444591479477799407652785320440738013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (240567290911830461979359851758673730902222957397388997038263926602203690065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48113458182366092395871970351734746180444591479477799407652785320440738013 + (252960316639821896561753153123900717628516720207583253350852151352891879 : Int) * 5) * (240567290911830461979359851758673730902222957397388997038263926602203690065 : Int) = (49378259765565201878680736117354249768587175080515715674407046077205197408 : Int) * 5 * 48113458182366092395871970351734746180444591479477799407652785320440738013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH3)) = N3.frac (49378259765565201878680736117354249768587175080515715674407046077205197408) (240567290911830461979359851758673730902222957397388997038263926602203690065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (240567290911830461979359851758673730902222957397388997038263926602203690065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (240567290911830461979359851758673730902222957397388997038263926602203690065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49378259765565201878680736117354249768587175080515715674407046077205197408 : Int) * 240567290911830461979359851758673730902222957397388997038263926602203690065 = (49378259765565201878680736117354249768587175080515715674407046077205197408 : Int) * 240567290911830461979359851758673730902222957397388997038263926602203690065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH3)) = q11EdgeS002G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 2 3 q11EdgeS002G012082P04LogH3 q11EdgeS002G012082P04LogH2 q11EdgeS002G012082P04LogH3_exact hBridge32
theorem q11EdgeS002G012082P04LogH1_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 1 5 = q11EdgeS002G012082P04LogH1 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH1 = N3.frac (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161) (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH2 = N3.frac (49378259765565201878680736117354249768587175080515715674407046077205197408) (240567290911830461979359851758673730902222957397388997038263926602203690065) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (240567290911830461979359851758673730902222957397388997038263926602203690065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (49378259765565201878680736117354249768587175080515715674407046077205197408 : Int) * (205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785 : Int) = (1510360457117203326550826750052007592006104527629280524770171741557535310676489063341758410525792 : Int) * 854919617291508425365489 * 240567290911830461979359851758673730902222957397388997038263926602203690065 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH2) = N3.frac (1510360457117203326550826750052007592006104527629280524770171741557535310676489063341758410525792) (205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785 + (1510360457117203326550826750052007592006104527629280524770171741557535310676489063341758410525792 : Int) * 3) * (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 : Int) = (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161 : Int) * 3 * 205665696279197071492476596797401699063668227430389864691444262590840379182998548594949122103166785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH2)) = N3.frac (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161) (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161 : Int) * 616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 = (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161 : Int) * 616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH2)) = q11EdgeS002G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 1 4 q11EdgeS002G012082P04LogH2 q11EdgeS002G012082P04LogH1 q11EdgeS002G012082P04LogH2_exact hBridge32
theorem q11EdgeS002G012082P04LogH0_exact : hsum (q11EdgeS002G012082P04LogY ^ 2) 0 6 = q11EdgeS002G012082P04LogH0 := by
  have hBridge1 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt2 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge6 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge8 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P04LogH0 = N3.frac (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028) (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P04LogH1 = N3.frac (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161) (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355) := rfl
  have hInt19 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30587559470260630001649 : Int) * (210196777650548681472129077047557721839686541013277706265754777815512985115028015784974397334744161 : Int) * (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) = (2143135478947769419721504093635406537375858565498908695508966521861192908712477000489104591704205199009843940628807707163 : Int) * 854919617291508425365489 * 616997088837591214477429790392205097191004682291169594074332787772521137548995645784847366309500355 := rfl
  have hBridge23 : ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH1) = N3.frac (2143135478947769419721504093635406537375858565498908695508966521861192908712477000489104591704205199009843940628807707163) (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 + (2143135478947769419721504093635406537375858565498908695508966521861192908712477000489104591704205199009843940628807707163 : Int) * 1) * (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) = (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028 : Int) * 1 * 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH1)) = N3.frac (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028) (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028 : Int) * 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 = (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028 : Int) * 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P04LogY ^ 2) * q11EdgeS002G012082P04LogH1)) = q11EdgeS002G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 0 5 q11EdgeS002G012082P04LogH1 q11EdgeS002G012082P04LogH0 q11EdgeS002G012082P04LogH1_exact hBridge32
theorem q11EdgeS002G012082P04LogP0_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P04LogP0 := by
  have hBridge1 : q11EdgeS002G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P04LogP1_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P04LogP1 := by
  have hBridge1 : q11EdgeS002G012082P04LogP1 = N3.frac (30587559470260630001649) (854919617291508425365489) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30587559470260630001649 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 1 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP0 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30587559470260630001649 : Int) * 854919617291508425365489 = (30587559470260630001649 : Int) * 854919617291508425365489 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP0 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 0 q11EdgeS002G012082P04LogP0 q11EdgeS002G012082P04LogP1 q11EdgeS002G012082P04LogP0_exact hBridge19
theorem q11EdgeS002G012082P04LogP2_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P04LogP2 := by
  have hBridge1 : q11EdgeS002G012082P04LogP2 = N3.frac (935598794346730752250277899129819557742719201) (730887552029859231816451043854492870623232209121) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP1 = N3.frac (30587559470260630001649) (854919617291508425365489) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (730887552029859231816451043854492870623232209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30587559470260630001649 : Int) * (30587559470260630001649 : Int) * (730887552029859231816451043854492870623232209121 : Int) = (935598794346730752250277899129819557742719201 : Int) * 854919617291508425365489 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP1 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (935598794346730752250277899129819557742719201) (730887552029859231816451043854492870623232209121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (730887552029859231816451043854492870623232209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (730887552029859231816451043854492870623232209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (935598794346730752250277899129819557742719201 : Int) * 730887552029859231816451043854492870623232209121 = (935598794346730752250277899129819557742719201 : Int) * 730887552029859231816451043854492870623232209121 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP1 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 1 q11EdgeS002G012082P04LogP1 q11EdgeS002G012082P04LogP2 q11EdgeS002G012082P04LogP1_exact hBridge19
theorem q11EdgeS002G012082P04LogP3_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P04LogP3 := by
  have hBridge1 : q11EdgeS002G012082P04LogP3 = N3.frac (28617683762384771799846602411496765912135435647097940826074373962449) (624850106264494706439895718853698002343436252980231161138347861304425169) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP2 = N3.frac (935598794346730752250277899129819557742719201) (730887552029859231816451043854492870623232209121) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (730887552029859231816451043854492870623232209121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (624850106264494706439895718853698002343436252980231161138347861304425169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935598794346730752250277899129819557742719201 : Int) * (30587559470260630001649 : Int) * (624850106264494706439895718853698002343436252980231161138347861304425169 : Int) = (28617683762384771799846602411496765912135435647097940826074373962449 : Int) * 730887552029859231816451043854492870623232209121 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP2 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (28617683762384771799846602411496765912135435647097940826074373962449) (624850106264494706439895718853698002343436252980231161138347861304425169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (624850106264494706439895718853698002343436252980231161138347861304425169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (624850106264494706439895718853698002343436252980231161138347861304425169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28617683762384771799846602411496765912135435647097940826074373962449 : Int) * 624850106264494706439895718853698002343436252980231161138347861304425169 = (28617683762384771799846602411496765912135435647097940826074373962449 : Int) * 624850106264494706439895718853698002343436252980231161138347861304425169 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP2 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 2 q11EdgeS002G012082P04LogP2 q11EdgeS002G012082P04LogP3 q11EdgeS002G012082P04LogP2_exact hBridge19
theorem q11EdgeS002G012082P04LogP4_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P04LogP4 := by
  have hBridge1 : q11EdgeS002G012082P04LogP4 = N3.frac (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401) (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP3 = N3.frac (28617683762384771799846602411496765912135435647097940826074373962449) (624850106264494706439895718853698002343436252980231161138347861304425169) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (624850106264494706439895718853698002343436252980231161138347861304425169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28617683762384771799846602411496765912135435647097940826074373962449 : Int) * (30587559470260630001649 : Int) * (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 : Int) = (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401 : Int) * 624850106264494706439895718853698002343436252980231161138347861304425169 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP3 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401) (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401 : Int) * 534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 = (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401 : Int) * 534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP3 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 3 q11EdgeS002G012082P04LogP3 q11EdgeS002G012082P04LogP4 q11EdgeS002G012082P04LogP3_exact hBridge19
theorem q11EdgeS002G012082P04LogP5_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P04LogP5 := by
  have hBridge1 : q11EdgeS002G012082P04LogP5 = N3.frac (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249) (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP4 = N3.frac (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401) (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875345103983056183416367791737469247734566882026204223513905309918992602850059725534078401 : Int) * (30587559470260630001649 : Int) * (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 : Int) = (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249 : Int) * 534196613712200185694744407265978439126410980338674973224530552184000984890905321025841875592641 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP4 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249) (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249 : Int) * 456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 = (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249 : Int) * 456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP4 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 4 q11EdgeS002G012082P04LogP4 q11EdgeS002G012082P04LogP5 q11EdgeS002G012082P04LogP4_exact hBridge19
theorem q11EdgeS002G012082P04LogP6_exact : (q11EdgeS002G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P04LogP6 := by
  have hBridge1 : q11EdgeS002G012082P04LogP6 = N3.frac (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601) (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561) := rfl
  have hBridge2 : q11EdgeS002G012082P04LogP5 = N3.frac (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249) (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449) := rfl
  have hBridge3 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hInt4 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge8 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge10 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge9.trans hBridge8
  have hInt11 : (456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26774670425083206078493925610714282826391354377281142741073541434331607027664910245962730470595702811058325283249 : Int) * (30587559470260630001649 : Int) * (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 : Int) = (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601 : Int) * 456695164553253944680299633138363110917259459436668172915706845502546685450954448125849726307376936067967640768903766449 * 854919617291508425365489 := rfl
  have hBridge15 : (q11EdgeS002G012082P04LogP5 * (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601) (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601 : Int) * 390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 = (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601 : Int) * 390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 := rfl
  have hBridge19 : (q11EdgeS002G012082P04LogP5 * (q11EdgeS002G012082P04LogY ^ 2)) = q11EdgeS002G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04LogY ^ 2) 5 q11EdgeS002G012082P04LogP5 q11EdgeS002G012082P04LogP6 q11EdgeS002G012082P04LogP5_exact hBridge19
def q11EdgeS002G012082P04LogPositive : QI := ⟨((1103228306893 : Rat) / 1099511627776), ((1103228308705 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P04LogPositive_exact : logPos q11EdgeS002G012082P04LogArgument q11EdgeS002G012082P04LogK = q11EdgeS002G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P04LogArgument q11EdgeS002G012082P04LogK q11EdgeS002G012082P04LogDown q11EdgeS002G012082P04LogUp q11EdgeS002G012082P04LogY q11EdgeS002G012082P04LogH0 q11EdgeS002G012082P04LogP6 q11EdgeS002G012082P04LogPositive
    q11EdgeS002G012082P04LogDown_exact q11EdgeS002G012082P04LogUp_exact q11EdgeS002G012082P04LogY_exact q11EdgeS002G012082P04LogH0_exact q11EdgeS002G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04LogDown = N3.frac (374862819545) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P04LogUp = N3.frac (749725639091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P04LogY = N3.frac (-174892994343) (924618633433) := rfl
  have hBridge7 : q11EdgeS002G012082P04LogH0 = N3.frac (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028) (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865) := rfl
  have hBridge8 : q11EdgeS002G012082P04LogP6 = N3.frac (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601) (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374862819545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374862819544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (924618633433 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 924618633432 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-174892994343 : Int) * 1 < (0 : Int) * 924618633433 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174892994342 rfl
  have hBridge16 : q11EdgeS002G012082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P04LogY) = N3.frac (174892994343) (924618633433) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-174892994343) (924618633433))
  have hInt18 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-174892994343 : Int) * (177970773831950538121636862851905204240520750448616155268056102040341666807329939528941249220044325585177385636656757790028 : Int) * (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) = (-31125841541010657896363241700658523732009655219583939955474545502748105890721545984969653984620565396777678670803339793604088185811604 : Int) * 924618633433 * 175827638353002768701915358758269797703144891883117246572547135518480473898617462528452144628340120386167541696027950082865 := rfl
  have hBridge22 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0) = N3.frac (-31125841541010657896363241700658523732009655219583939955474545502748105890721545984969653984620565396777678670803339793604088185811604) (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-31125841541010657896363241700658523732009655219583939955474545502748105890721545984969653984620565396777678670803339793604088185811604 : Int) * (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) = (-62251683082021315792726483401317047464019310439167879910949091005496211781443091969939307969241130793555357341606679587208176371623208 : Int) * 1 * 162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) = N3.frac (-62251683082021315792726483401317047464019310439167879910949091005496211781443091969939307969241130793555357341606679587208176371623208) (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361005931283115238500700416210265658185609108646770574192349707316225323978103673904547517592473294224779387767190083046807899109543106796459869062680929913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (174892994343 : Int) * (818971823923861028021239305182679273786002184374042001574215887866869731143430493945430471218951849497836598809641827572038365262077601 : Int) * (361005931283115238500700416210265658185609108646770574192349707316225323978103673904547517592473294224779387767190083046807899109543106796459869062680929913 : Int) = (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 924618633433 * 390437655298750326780772894844085404363812045908921195527958638545649158995303946096856247252952060251473588547400622420490881024101701520678561 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) = N3.frac (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143) (361005931283115238500700416210265658185609108646770574192349707316225323978103673904547517592473294224779387767190083046807899109543106796459869062680929913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (924618633433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-174892994343 : Int) * (-174892994343 : Int) * (854919617291508425365489 : Int) = (30587559470260630001649 : Int) * 924618633433 * 924618633433 := rfl
  have hBridge37 : (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) = N3.frac (30587559470260630001649) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P04LogY ^ 2) = (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogY) := pow_two q11EdgeS002G012082P04LogY
  have hBridge39 : (q11EdgeS002G012082P04LogY ^ 2) = N3.frac (30587559470260630001649) (854919617291508425365489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 854919617291508425365489 - (30587559470260630001649 : Int) * 1) * (854919617291508425365489 : Int) = (824332057821247795363840 : Int) * 1 * 854919617291508425365489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2)) = N3.frac (824332057821247795363840) (854919617291508425365489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (361005931283115238500700416210265658185609108646770574192349707316225323978103673904547517592473294224779387767190083046807899109543106796459869062680929913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (854919617291508425365489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (348089757447705474772630767985244571972275490242062005370075831726844947796876101400325176791758648059816386634827647224441517671317344477723544262048481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (824332057821247795363840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 854919617291508425365489 * (348089757447705474772630767985244571972275490242062005370075831726844947796876101400325176791758648059816386634827647224441517671317344477723544262048481280 : Int) = (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 361005931283115238500700416210265658185609108646770574192349707316225323978103673904547517592473294224779387767190083046807899109543106796459869062680929913 * (824332057821247795363840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))) = N3.frac (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143) (348089757447705474772630767985244571972275490242062005370075831726844947796876101400325176791758648059816386634827647224441517671317344477723544262048481280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (348089757447705474772630767985244571972275490242062005370075831726844947796876101400325176791758648059816386634827647224441517671317344477723544262048481280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * (174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 : Int) = (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 1 * 348089757447705474772630767985244571972275490242062005370075831726844947796876101400325176791758648059816386634827647224441517671317344477723544262048481280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2)))) = N3.frac (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143) (174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G012082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((749725639091 : Int) * 549755813888 - (374862819545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749725639090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374862819545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (749725639090 : Int) = (1 : Int) * 1099511627776 * (374862819545 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) / q11EdgeS002G012082P04LogDown) = N3.frac (1) (749725639090) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-62251683082021315792726483401317047464019310439167879910949091005496211781443091969939307969241130793555357341606679587208176371623208 : Int) * 174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 - (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545) * (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) = (-5131605812812776307187927831497828843421895485362797063294005743128954634177053358383231342668928932023435135885249954731380298530312400714015833165015657883 : Int) * 162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 * 174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) = N3.frac (-5131605812812776307187927831497828843421895485362797063294005743128954634177053358383231342668928932023435135885249954731380298530312400714015833165015657883) (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5131605812812776307187927831497828843421895485362797063294005743128954634177053358383231342668928932023435135885249954731380298530312400714015833165015657883 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) * (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Int) = (1282382641015147095672601351732539081505795584325862284700571118904700547294937297069599264838669504255826049466711758491751549183904938837892201970621184552358008184910677 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogK : Rat) * L2.lo)) = N3.frac (1282382641015147095672601351732539081505795584325862284700571118904700547294937297069599264838669504255826049466711758491751549183904938837892201970621184552358008184910677) (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-62251683082021315792726483401317047464019310439167879910949091005496211781443091969939307969241130793555357341606679587208176371623208 : Int) * 174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 + (143232434568592218836436770285163576811838628224314970777363736371361170225985920299211867153595970128614523666353048683412687240759505584120011143 : Int) * 162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545) * (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) = (-5131605790754981383624726130686566219506704656339648316749500243414939232987433143581399616590301390369655736078613310113010801284758565637051973210533941861 : Int) * 162573510693705158849230362344705348139799192139362402490022235537076071692833903991087506846993913794584936639162410289790975409425545 * 174044878723852737386315383992622285986137745121031002685037915863422473898438050700162588395879324029908193317413823612220758835658672238861772131024240640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) = N3.frac (-5131605790754981383624726130686566219506704656339648316749500243414939232987433143581399616590301390369655736078613310113010801284758565637051973210533941861) (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749725639090 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5131605790754981383624726130686566219506704656339648316749500243414939232987433143581399616590301390369655736078613310113010801284758565637051973210533941861 : Int) * 749725639090 + (1 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) * (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) = (-5131605790737106237087116660470273626840061729004819978413608229514481390608052645062746868425137237604676153725748399655169272836062600912330746306931348069 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 * 749725639090 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) / q11EdgeS002G012082P04LogDown)) = N3.frac (-5131605790737106237087116660470273626840061729004819978413608229514481390608052645062746868425137237604676153725748399655169272836062600912330746306931348069) (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5131605790737106237087116660470273626840061729004819978413608229514481390608052645062746868425137237604676153725748399655169272836062600912330746306931348069 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280) * (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Int) = (1282382643120447052006487887601281884901956313304290259107982954228331072691522432754895469903838948743071992609837957353523789580893953333547937341140416857768842774695083 : Int) * 13401455661736660778746284567431916020932606374319387206747919521483530490179729903912519306482707950302930885440864418140998430345717762392356454088866529280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) / q11EdgeS002G012082P04LogDown)) + ((q11EdgeS002G012082P04LogK : Rat) * L2.hi)) = N3.frac (1282382643120447052006487887601281884901956313304290259107982954228331072691522432754895469903838948743071992609837957353523789580893953333547937341140416857768842774695083) (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103228306893 : Int) * 1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 ≤ (1282382641015147095672601351732539081505795584325862284700571118904700547294937297069599264838669504255826049466711758491751549183904938837892201970621184552358008184910677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 906929590843951207908649309539837352125028480131140037453678522723790091047125667270557885438731684260051198663026521598552015193063440494581301036555478500269669432164352 rfl
  have hInt115 : (1282382641015147095672601351732539081505795584325862284700571118904700547294937297069599264838669504255826049466711758491751549183904938837892201970621184552358008184910677 : Int) * 1099511627776 < ((1103228306893 : Int)+1) * 1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371132815861586662378891561835429297210127614831875252496493855957729464061872622210845399252383499599099772314839118864418568755617223796071589558772521499730330567835647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogK : Rat) * L2.lo))) = N3.frac (1103228306893) 1099511627776 := root129_rdn_cert (1103228306893 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103228308705 : Int)-1) * 1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 < (1282382643120447052006487887601281884901956313304290259107982954228331072691522432754895469903838948743071992609837957353523789580893953333547937341140416857768842774695083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137692992528174518703341289730159514155456232378305993584155467293306277757079116369161379258590331888675413647026102222600261440877687872096027333699390740807131393425407 rfl
  have hInt119 : (1282382643120447052006487887601281884901956313304290259107982954228331072691522432754895469903838948743071992609837957353523789580893953333547937341140416857768842774695083 : Int) * 1099511627776 ≤ (1103228308705 : Int) * 1278062406705537870287540871375266649335156094963015289950172378681519555108998289481403284691115183859150970977865640462970583948680664290652890595328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140369414177363351584199581645107135179699862584709296366016911388213277351919173112241905432524851970475557330839538240370322507802976418556863261628609259192868606574592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) / q11EdgeS002G012082P04LogDown)) + ((q11EdgeS002G012082P04LogK : Rat) * L2.hi))) = N3.frac (1103228308705) 1099511627776 := root129_rup_cert (1103228308705 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P04LogPositive.lo = N3.frac (1103228306893) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082P04LogPositive.hi = N3.frac (1103228308705) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103228306893 : Int) * 1099511627776 = (1103228306893 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogK : Rat) * L2.lo))) = q11EdgeS002G012082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103228308705 : Int) * 1099511627776 = (1103228308705 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P04LogY * q11EdgeS002G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P04LogY) * q11EdgeS002G012082P04LogP6) / ((1 : Rat) - (q11EdgeS002G012082P04LogY ^ 2))))) + ((q11EdgeS002G012082P04LogUp - q11EdgeS002G012082P04LogDown) / q11EdgeS002G012082P04LogDown)) + ((q11EdgeS002G012082P04LogK : Rat) * L2.hi))) = q11EdgeS002G012082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P04LogValue : QI := ⟨((1103228306893 : Rat) / 1099511627776), ((1103228308705 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P04LogValue_exact : logI q11EdgeS002G012082P04LogArgument = q11EdgeS002G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P04LogArgument q11EdgeS002G012082P04LogK q11EdgeS002G012082P04LogPositive q11EdgeS002G012082P04LogValue q11EdgeS002G012082P04LogK_exact q11EdgeS002G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04LogArgument = N3.frac (4304851760723466988133926864313208865339001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (4304851760723466988133926864313208865339001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4304851760723466988133926864313208865339000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P04LogPositive.lo = N3.frac (1103228306893) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082P04LogPositive.hi = N3.frac (1103228308705) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P04LogValue.lo = N3.frac (1103228306893) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082P04LogValue.hi = N3.frac (1103228308705) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1103228306893 : Int) * 1099511627776 = (1103228306893 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082P04LogPositive.lo = q11EdgeS002G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1103228308705 : Int) * 1099511627776 = (1103228308705 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P04LogPositive.hi = q11EdgeS002G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P04AtanMagnitude : Rat := ((2064817082237876138251 : Rat) / 203426098675000000000)
def q11EdgeS002G012082P04AtanReduced : Rat := ((203426098675000000000 : Rat) / 2064817082237876138251)
def q11EdgeS002G012082P04AtanRatio : Rat := ((203426098675000000000 : Rat) / 2064817082237876138251)
def q11EdgeS002G012082P04AtanDown : Rat := ((108324055825 : Rat) / 1099511627776)
def q11EdgeS002G012082P04AtanUp : Rat := ((54162027913 : Rat) / 549755813888)
def q11EdgeS002G012082P04AtanIndex : Nat := 0
theorem q11EdgeS002G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P04AtanArgument = q11EdgeS002G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P04AtanArgument = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (2064817082237876138251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2064817082237876138251 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P04AtanMagnitude = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2064817082237876138251 : Int) * 203426098675000000000 = (2064817082237876138251 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082P04AtanArgument = q11EdgeS002G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P04AtanMagnitude = q11EdgeS002G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P04AtanMagnitude = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (2064817082237876138251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861390983562876138250 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (2064817082237876138251 : Int) = (203426098675000000000 : Int) * 1 * (2064817082237876138251 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P04AtanMagnitude) = N3.frac (203426098675000000000) (2064817082237876138251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P04AtanReduced = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hInt14 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 2064817082237876138251 = (203426098675000000000 : Int) * 2064817082237876138251 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P04AtanMagnitude) = q11EdgeS002G012082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P04AtanIndex_exact : atIdx q11EdgeS002G012082P04AtanReduced = q11EdgeS002G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P04AtanReduced = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2064817082237876138251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064817082237876138250 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (203426098675000000000 : Int) * 8 < (1 : Int) * 2064817082237876138251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437408292837876138250 rfl
  have hBridge13 : q11EdgeS002G012082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P04AtanIndex]
theorem q11EdgeS002G012082P04AtanRatio_exact : (q11EdgeS002G012082P04AtanReduced - (q11EdgeS002G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P04AtanReduced * ((q11EdgeS002G012082P04AtanIndex : Rat) / 4)) = q11EdgeS002G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P04AtanReduced = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 1 - (0 : Int) * 2064817082237876138251) * (2064817082237876138251 : Int) = (203426098675000000000 : Int) * 2064817082237876138251 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P04AtanReduced - ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (203426098675000000000) (2064817082237876138251) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2064817082237876138251 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P04AtanReduced * ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P04AtanReduced * ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (203426098675000000000 : Int) * 1 * (2064817082237876138251 : Int) = (203426098675000000000 : Int) * 2064817082237876138251 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P04AtanReduced - ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P04AtanReduced * ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203426098675000000000) (2064817082237876138251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P04AtanRatio = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hInt35 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2064817082237876138251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (203426098675000000000 : Int) * 2064817082237876138251 = (203426098675000000000 : Int) * 2064817082237876138251 := rfl
  have hBridge38 : ((q11EdgeS002G012082P04AtanReduced - ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P04AtanReduced * ((q11EdgeS002G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P04AtanDown_exact : rdn q11EdgeS002G012082P04AtanRatio = q11EdgeS002G012082P04AtanDown := by
  have hBridge1 : q11EdgeS002G012082P04AtanRatio = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hInt2 : 0 < (2064817082237876138251 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108324055825 : Int) * 2064817082237876138251 ≤ (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1521136067463258137925 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 < ((108324055825 : Int)+1) * 2064817082237876138251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543681014774618000325 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P04AtanRatio) = N3.frac (108324055825) 1099511627776 := root129_rdn_cert (108324055825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108324055825 : Int) * 1099511627776 = (108324055825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P04AtanRatio) = q11EdgeS002G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P04AtanUp_exact : rup q11EdgeS002G012082P04AtanRatio = q11EdgeS002G012082P04AtanUp := by
  have hBridge1 : q11EdgeS002G012082P04AtanRatio = N3.frac (203426098675000000000) (2064817082237876138251) := rfl
  have hInt2 : 0 < (2064817082237876138251 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108324055826 : Int)-1) * 2064817082237876138251 < (203426098675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521136067463258137924 rfl
  have hInt4 : (203426098675000000000 : Int) * 1099511627776 ≤ (108324055826 : Int) * 2064817082237876138251 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543681014774618000326 rfl
  have hBridge5 : (rup q11EdgeS002G012082P04AtanRatio) = N3.frac (108324055826) 1099511627776 := root129_rup_cert (108324055826 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P04AtanUp = N3.frac (54162027913) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108324055826 : Int) * 549755813888 = (54162027913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P04AtanRatio) = q11EdgeS002G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P04AtanH0 : Rat := ((1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G012082P04AtanH1 : Rat := ((490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G012082P04AtanH2 : Rat := ((1215999635572864635766575007695272395212201277136084127004127100332567657893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G012082P04AtanH3 : Rat := ((143605040863765028357235163179332533056081454783999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G012082P04AtanH4 : Rat := ((13192577106127521473892311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P04AtanP1 : Rat := ((11734101070377716430625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082P04AtanP2 : Rat := ((137689127929839470445649456239464090437890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082P04AtanP3 : Rat := ((1615658143420903661022056621510384650504571662858530990129150390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082P04AtanP4 : Rat := ((18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082P04AtanP5 : Rat := ((222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082P04AtanP6 : Rat := ((2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082P04AtanH6_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 6 0 = q11EdgeS002G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P04AtanH5_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 5 1 = q11EdgeS002G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11734101070377716430625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH6)) = q11EdgeS002G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 5 0 q11EdgeS002G012082P04AtanH6 q11EdgeS002G012082P04AtanH5 q11EdgeS002G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e7b50d2cd237549 : q11EdgeS002G012082P04AtanH4 = N3.frac (13192577106127521473892311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanH4_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 4 2 = q11EdgeS002G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH4 = N3.frac (13192577106127521473892311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e7b50d2cd237549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11734101070377716430625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11734101070377716430625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH5) = N3.frac (-11734101070377716430625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11734101070377716430625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13192577106127521473892311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH5)) = N3.frac (13192577106127521473892311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13192577106127521473892311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13192577106127521473892311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH5)) = q11EdgeS002G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 4 1 q11EdgeS002G012082P04AtanH5 q11EdgeS002G012082P04AtanH4 q11EdgeS002G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_442041aa610017ca : q11EdgeS002G012082P04AtanH3 = N3.frac (143605040863765028357235163179332533056081454783999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanH3_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 3 3 = q11EdgeS002G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH3 = N3.frac (143605040863765028357235163179332533056081454783999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_442041aa610017ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH4 = N3.frac (13192577106127521473892311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e7b50d2cd237549
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11734101070377716430625 : Int) * (13192577106127521473892311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-154803033142051506418519322797069412836552424375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH4) = N3.frac (-154803033142051506418519322797069412836552424375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-154803033142051506418519322797069412836552424375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143605040863765028357235163179332533056081454783999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH4)) = N3.frac (143605040863765028357235163179332533056081454783999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143605040863765028357235163179332533056081454783999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143605040863765028357235163179332533056081454783999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH4)) = q11EdgeS002G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 3 2 q11EdgeS002G012082P04AtanH4 q11EdgeS002G012082P04AtanH3 q11EdgeS002G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ff8b9fe41bcf790e : q11EdgeS002G012082P04AtanH2 = N3.frac (1215999635572864635766575007695272395212201277136084127004127100332567657893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanH2_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 2 4 = q11EdgeS002G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH2 = N3.frac (1215999635572864635766575007695272395212201277136084127004127100332567657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff8b9fe41bcf790e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH3 = N3.frac (143605040863765028357235163179332533056081454783999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_442041aa610017ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11734101070377716430625 : Int) * (143605040863765028357235163179332533056081454783999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1685076063711140926930032063914027251249012679743962194829199432643569375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH3) = N3.frac (-1685076063711140926930032063914027251249012679743962194829199432643569375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1685076063711140926930032063914027251249012679743962194829199432643569375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215999635572864635766575007695272395212201277136084127004127100332567657893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH3)) = N3.frac (1215999635572864635766575007695272395212201277136084127004127100332567657893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215999635572864635766575007695272395212201277136084127004127100332567657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215999635572864635766575007695272395212201277136084127004127100332567657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH3)) = q11EdgeS002G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 2 3 q11EdgeS002G012082P04AtanH3 q11EdgeS002G012082P04AtanH2 q11EdgeS002G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_32df673470939b6b : q11EdgeS002G012082P04AtanH1 = N3.frac (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanH1_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 1 5 = q11EdgeS002G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH1 = N3.frac (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32df673470939b6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH2 = N3.frac (1215999635572864635766575007695272395212201277136084127004127100332567657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff8b9fe41bcf790e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11734101070377716430625 : Int) * (1215999635572864635766575007695272395212201277136084127004127100332567657893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2853732525070892805500722255072079093837788815980907659227610364254019514662218790338132013634625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH2) = N3.frac (-2853732525070892805500722255072079093837788815980907659227610364254019514662218790338132013634625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2853732525070892805500722255072079093837788815980907659227610364254019514662218790338132013634625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH2)) = N3.frac (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH2)) = q11EdgeS002G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 1 4 q11EdgeS002G012082P04AtanH2 q11EdgeS002G012082P04AtanH1 q11EdgeS002G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_676085d5b6e7d1b2 : q11EdgeS002G012082P04AtanH0 = N3.frac (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanH0_exact : hsum (-q11EdgeS002G012082P04AtanDown ^ 2) 0 6 = q11EdgeS002G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge8 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (-11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P04AtanH0 = N3.frac (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_676085d5b6e7d1b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P04AtanH1 = N3.frac (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_32df673470939b6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11734101070377716430625 : Int) * (490559272772659336227749291870094459379386955848405882198539001042678737140665748264966110068714431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5756272087725376081497207360993644911407279424943193313763914782991914064212228463109644360641877564153286858359747849375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH1) = N3.frac (-5756272087725376081497207360993644911407279424943193313763914782991914064212228463109644360641877564153286858359747849375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5756272087725376081497207360993644911407279424943193313763914782991914064212228463109644360641877564153286858359747849375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH1)) = N3.frac (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P04AtanDown ^ 2)) * q11EdgeS002G012082P04AtanH1)) = q11EdgeS002G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P04AtanDown ^ 2) 0 5 q11EdgeS002G012082P04AtanH1 q11EdgeS002G012082P04AtanH0 q11EdgeS002G012082P04AtanH1_exact hBridge33
theorem q11EdgeS002G012082P04AtanP0_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0488e50074ed09db : q11EdgeS002G012082P04AtanP1 = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP1_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP1 = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0488e50074ed09db
  have hBridge2 : q11EdgeS002G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP0 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11734101070377716430625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11734101070377716430625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP0 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 0 q11EdgeS002G012082P04AtanP0 q11EdgeS002G012082P04AtanP1 q11EdgeS002G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f66c229c9ce875a : q11EdgeS002G012082P04AtanP2 = N3.frac (137689127929839470445649456239464090437890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP2_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP2 = N3.frac (137689127929839470445649456239464090437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f66c229c9ce875a
  have hBridge2 : q11EdgeS002G012082P04AtanP1 = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0488e50074ed09db
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11734101070377716430625 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (137689127929839470445649456239464090437890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP1 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (137689127929839470445649456239464090437890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137689127929839470445649456239464090437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (137689127929839470445649456239464090437890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP1 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 1 q11EdgeS002G012082P04AtanP1 q11EdgeS002G012082P04AtanP2 q11EdgeS002G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8fa3cf36456fdef1 : q11EdgeS002G012082P04AtanP3 = N3.frac (1615658143420903661022056621510384650504571662858530990129150390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP3_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP3 = N3.frac (1615658143420903661022056621510384650504571662858530990129150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fa3cf36456fdef1
  have hBridge2 : q11EdgeS002G012082P04AtanP2 = N3.frac (137689127929839470445649456239464090437890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f66c229c9ce875a
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137689127929839470445649456239464090437890625 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1615658143420903661022056621510384650504571662858530990129150390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP2 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (1615658143420903661022056621510384650504571662858530990129150390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1615658143420903661022056621510384650504571662858530990129150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1615658143420903661022056621510384650504571662858530990129150390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP2 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 2 q11EdgeS002G012082P04AtanP2 q11EdgeS002G012082P04AtanP3 q11EdgeS002G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12db2c83d5078779 : q11EdgeS002G012082P04AtanP4 = N3.frac (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP4_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP4 = N3.frac (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12db2c83d5078779
  have hBridge2 : q11EdgeS002G012082P04AtanP3 = N3.frac (1615658143420903661022056621510384650504571662858530990129150390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fa3cf36456fdef1
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1615658143420903661022056621510384650504571662858530990129150390625 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP3 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP3 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 3 q11EdgeS002G012082P04AtanP3 q11EdgeS002G012082P04AtanP4 q11EdgeS002G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_378be891222fdb98 : q11EdgeS002G012082P04AtanP5 = N3.frac (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP5_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP5 = N3.frac (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378be891222fdb98
  have hBridge2 : q11EdgeS002G012082P04AtanP4 = N3.frac (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12db2c83d5078779
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18958295950079699736208989953918835710070819475599342663642068246746260262060699462890625 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP4 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP4 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 4 q11EdgeS002G012082P04AtanP4 q11EdgeS002G012082P04AtanP5 q11EdgeS002G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa4dc441ed741539 : q11EdgeS002G012082P04AtanP6 = N3.frac (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanP6_exact : (q11EdgeS002G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P04AtanP6 = N3.frac (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa4dc441ed741539
  have hBridge2 : q11EdgeS002G012082P04AtanP5 = N3.frac (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_378be891222fdb98
  have hBridge3 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (108324055825 : Int) * (108324055825 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11734101070377716430625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P04AtanDown ^ 2) = (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanDown) := pow_two q11EdgeS002G012082P04AtanDown
  have hBridge10 : (q11EdgeS002G012082P04AtanDown ^ 2) = N3.frac (11734101070377716430625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222458560800367731136925124130530874553126918439770822939031161104665478540298583168706152613682651519775390625 : Int) * (11734101070377716430625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P04AtanP5 * (q11EdgeS002G012082P04AtanDown ^ 2)) = N3.frac (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P04AtanP5 * (q11EdgeS002G012082P04AtanDown ^ 2)) = q11EdgeS002G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P04AtanDown ^ 2) 5 q11EdgeS002G012082P04AtanP5 q11EdgeS002G012082P04AtanP6 q11EdgeS002G012082P04AtanP5_exact hBridge19
def q11EdgeS002G012082P04AtanSeries : QI := ⟨((3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Rat) / (9009 * 2 ^ 520)), ((3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G012082P04AtanShifted : QI := ⟨((3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Rat) / (9009 * 2 ^ 520)), ((3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G012082P04AtanPositive : QI := ⟨((4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G012082P04AtanValue : QI := ⟨((1619133215745 : Rat) / 1099511627776), ((1619133215747 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_42249ab4c43d7c22 : q11EdgeS002G012082P04AtanSeries.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45f64a2e5a27c544 : q11EdgeS002G012082P04AtanSeries.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanSeries_exact : atser q11EdgeS002G012082P04AtanRatio = q11EdgeS002G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P04AtanRatio q11EdgeS002G012082P04AtanDown q11EdgeS002G012082P04AtanUp q11EdgeS002G012082P04AtanH0 q11EdgeS002G012082P04AtanP6 q11EdgeS002G012082P04AtanSeries
    q11EdgeS002G012082P04AtanDown_exact q11EdgeS002G012082P04AtanUp_exact q11EdgeS002G012082P04AtanH0_exact q11EdgeS002G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04AtanDown = N3.frac (108324055825) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P04AtanUp = N3.frac (54162027913) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082P04AtanH0 = N3.frac (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_676085d5b6e7d1b2
  have hBridge7 : q11EdgeS002G012082P04AtanP6 = N3.frac (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa4dc441ed741539
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (108324055825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108324055825 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (108324055825 : Int) * (1783742893426502276550054778837093583999078835005708701077883019299676887993458719415234585462493639620927611318754265060193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (193222264764979458139497722269557353973865542471734353529248837855437751619465694556768882591109894462004794406776638877837193517274225 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) = N3.frac (193222264764979458139497722269557353973865542471734353529248837855437751619465694556768882591109894462004794406776638877837193517274225) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (108324055825 : Int) * (2610351236402281303874754858162414185786351524032484285569341821565147295899883219468297971956025288003350262961015760898590087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) = N3.frac (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat)) = N3.frac (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((193222264764979458139497722269557353973865542471734353529248837855437751619465694556768882591109894462004794406776638877837193517274225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) - ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat))) = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((193222264764979458139497722269557353973865542471734353529248837855437751619465694556768882591109894462004794406776638877837193517274225 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (282763833054898492118282734063775311177892664012368656863448625387730204555406743476664636331898767742786616672017501082283724844455718994140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3036688002384565731335045755355682631277960177581539759028397770257722906700888563879533154922552644809823037745748052120698481970925444620163387775695249929925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) + ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat))) = N3.frac (3036688002384565731335045755355682631277960177581539759028397770257722906700888563879533154922552644809823037745748052120698481970925444620163387775695249929925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54162027913 : Int) * 1099511627776 - (108324055825 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082P04AtanUp - q11EdgeS002G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3036688002384565731335045755355682631277960177581539759028397770257722906700888563879533154922552644809823037745748052120698481970925444620163387775695249929925 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) + ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P04AtanUp - q11EdgeS002G012082P04AtanDown)) = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P04AtanSeries.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42249ab4c43d7c22
  have hBridge52 : q11EdgeS002G012082P04AtanSeries.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f64a2e5a27c544
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) - ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat))) = q11EdgeS002G012082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanH0) + ((q11EdgeS002G012082P04AtanDown * q11EdgeS002G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P04AtanUp - q11EdgeS002G012082P04AtanDown)) = q11EdgeS002G012082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fcf592a987917357 : q11EdgeS002G012082P04AtanShifted.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d900d5d9197cdc8 : q11EdgeS002G012082P04AtanShifted.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanShifted_exact : atanS q11EdgeS002G012082P04AtanReduced = q11EdgeS002G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P04AtanReduced q11EdgeS002G012082P04AtanRatio q11EdgeS002G012082P04AtanIndex q11EdgeS002G012082P04AtanSeries q11EdgeS002G012082P04AtanShifted
    q11EdgeS002G012082P04AtanIndex_exact q11EdgeS002G012082P04AtanRatio_exact q11EdgeS002G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04AtanSeries.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_42249ab4c43d7c22
  have hBridge5 : q11EdgeS002G012082P04AtanSeries.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f64a2e5a27c544
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P04AtanSeries.lo) = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P04AtanSeries.hi) = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P04AtanShifted.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf592a987917357
  have hBridge17 : q11EdgeS002G012082P04AtanShifted.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d900d5d9197cdc8
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P04AtanSeries.lo) = q11EdgeS002G012082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P04AtanSeries.hi) = q11EdgeS002G012082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_156de056b2b7d133 : q11EdgeS002G012082P04AtanPositive.lo = N3.frac (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c914f1ad38bba02f : q11EdgeS002G012082P04AtanPositive.hi = N3.frac (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P04AtanPositive_exact : atanP q11EdgeS002G012082P04AtanMagnitude = q11EdgeS002G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P04AtanMagnitude q11EdgeS002G012082P04AtanReduced q11EdgeS002G012082P04AtanShifted q11EdgeS002G012082P04AtanPositive
    q11EdgeS002G012082P04AtanReduced_exact q11EdgeS002G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04AtanMagnitude = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (2064817082237876138251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1861390983562876138250 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS002G012082P04AtanShifted.lo = N3.frac (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf592a987917357
  have hBridge24 : q11EdgeS002G012082P04AtanShifted.hi = N3.frac (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d900d5d9197cdc8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3036688002412689564024842529368199440721166812830028879695666495355813051750153537874560423394216482492322036913926932943171234236590535433058095938019618125509 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P04AtanShifted.hi) = N3.frac (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3036688002384173820662431666045606691408547785000247199796076627299310166906101169816019361176093987623867026053656549869991065714425399377528972149169371023675 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P04AtanShifted.lo) = N3.frac (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P04AtanPositive.lo = N3.frac (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_156de056b2b7d133
  have hBridge46 : q11EdgeS002G012082P04AtanPositive.hi = N3.frac (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c914f1ad38bba02f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P04AtanShifted.hi) = q11EdgeS002G012082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P04AtanShifted.lo) = q11EdgeS002G012082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P04AtanValue_exact : atanI q11EdgeS002G012082P04AtanArgument = q11EdgeS002G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P04AtanArgument q11EdgeS002G012082P04AtanMagnitude q11EdgeS002G012082P04AtanPositive q11EdgeS002G012082P04AtanValue
    q11EdgeS002G012082P04AtanMagnitude_exact q11EdgeS002G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04AtanArgument = N3.frac (2064817082237876138251) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (2064817082237876138251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2064817082237876138251 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P04AtanPositive.lo = N3.frac (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_156de056b2b7d133
  have hBridge10 : q11EdgeS002G012082P04AtanPositive.hi = N3.frac (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c914f1ad38bba02f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619133215745 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 701993975644424225468909052792665342558887571066703061233756035644240723534082426188316859182755148800179952248605518442278048926181714365161505534371313600112748749737951232 rfl
  have hInt13 : (4342673460208101128927405221414277712252169329812330128195935438784629760587940397481621051505708472867266201217758434267561892072984461585439719550559679910172337187395999307 : Int) * 1099511627776 < ((1619133215745 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2247003623009209985225973545079318733673085248213494007611741157873566213646888880306021166993651906377053861481913349529925777496006436236582164970897524799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P04AtanPositive.lo) = N3.frac (1619133215745) 1099511627776 := root129_rdn_cert (1619133215745 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619133215747 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 743088804401409106724990410339618805188234456648581076622602518992022156752404311044753840406551256848814951477838482858813090626237521922740763893682398905878453218101428223 rfl
  have hInt17 : (4342673460210820602147946533500658137382851215395930397383437415236883148127531154023640653190869701362137851948565547274883852969999056968194064849667600100230349057988749749 : Int) * 1099511627776 ≤ (1619133215747 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2205908794252225103969892187532365271043738362631615992222894674525784780428566995449584185769855798328418862252680385113390735795950628679002906611586439494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G012082P04AtanPositive.hi) = N3.frac (1619133215747) 1099511627776 := root129_rup_cert (1619133215747 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P04AtanValue.lo = N3.frac (1619133215745) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P04AtanValue.hi = N3.frac (1619133215747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619133215745 : Int) * 1099511627776 = (1619133215745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P04AtanPositive.lo) = q11EdgeS002G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619133215747 : Int) * 1099511627776 = (1619133215747 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P04AtanPositive.hi) = q11EdgeS002G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P04 : EV := ⟨⟨((-319161762551 : Rat) / 549755813888), ((-638323523611 : Rat) / 1099511627776)⟩, ⟨((1103228306893 : Rat) / 2199023255552), ((1103228308705 : Rat) / 2199023255552)⟩, ⟨((1619133215745 : Rat) / 1099511627776), ((1619133215747 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P04AtU_exact : edge q11EdgeS002G012082P04U q11EdgeS002G012082Y = q11EdgeS002G012082P04 := by
  refine q11Edge082_exact q11EdgeS002G012082P04U q11EdgeS002G012082Y q11EdgeS002G012082P04LogArgument q11EdgeS002G012082P04AtanArgument q11EdgeS002G012082P04LogValue q11EdgeS002G012082P04AtanValue q11EdgeS002G012082P04
    q11EdgeS002G012082P04LogArgument_exact q11EdgeS002G012082P04AtanArgument_exact q11EdgeS002G012082P04LogValue_exact q11EdgeS002G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P04U = N3.frac (2064817082237876138251) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (2064817082237876138251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2064817082237876138251 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P04LogValue.lo = N3.frac (1103228306893) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082P04LogValue.hi = N3.frac (1103228308705) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1103228306893 : Int) * (2199023255552 : Int) = (1103228306893 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) = N3.frac (1103228306893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1103228308705 : Int) * (2199023255552 : Int) = (1103228308705 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) = N3.frac (1103228308705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P04AtanValue.lo = N3.frac (1619133215745) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P04AtanValue.hi = N3.frac (1619133215747) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1103228306893 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095794948659 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1095794948659) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2064817082237876138251 : Int) * (-1095794948659 : Int) * (2762661393721603977761773322240000 : Int) = (-2262616128621079663739955731055409 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2262616128621079663739955731055409) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1619133215745 : Int) * (4316658427690006215252770816 : Int) = (1029293604106601355118359375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.lo) = N3.frac (1029293604106601355118359375) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2262616128621079663739955731055409 : Int) * 4316658427690006215252770816 + (1029293604106601355118359375 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-1603868221992854796464205731055409 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.lo)) = N3.frac (-1603868221992854796464205731055409) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1103228308705 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095794946847 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1095794946847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2064817082237876138251 : Int) * (-1095794946847 : Int) * (2762661393721603977761773322240000 : Int) = (-2262616124879631110724924168544597 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2262616124879631110724924168544597) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1619133215747 : Int) * (4316658427690006215252770816 : Int) = (1029293604107872768235078125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.hi) = N3.frac (1029293604107872768235078125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2262616124879631110724924168544597 : Int) * 4316658427690006215252770816 + (1029293604107872768235078125 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-1603868218250592539054474168544597 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.hi)) = N3.frac (-1603868218250592539054474168544597) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-638323525102 : Int) * 2762661393721603977761773322240000 ≤ (-1603868221992854796464205731055409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015881996952350363217750829039616 rfl
  have hInt80 : (-1603868221992854796464205731055409 : Int) * 1099511627776 < ((-638323525102 : Int)+1) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746779396769253614544022493200383 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.lo))) = N3.frac (-638323525102) 1099511627776 := root129_rdn_cert (-638323525102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-638323523611 : Int)-1) * 2762661393721603977761773322240000 < (-1603868218250592539054474168544597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311271561024691177642300410953727 rfl
  have hInt84 : (-1603868218250592539054474168544597 : Int) * 1099511627776 ≤ (-638323523611 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2451389832696912800119472911286272 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.hi))) = N3.frac (-638323523611) 1099511627776 := root129_rup_cert (-638323523611 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P04.g.lo = N3.frac (-319161762551) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-638323525102 : Int) * 549755813888 = (-319161762551 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.lo))) = q11EdgeS002G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P04.g.hi = N3.frac (-638323523611) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-638323523611 : Int) * 1099511627776 = (-638323523611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P04AtanValue.hi))) = q11EdgeS002G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P04.l.lo = N3.frac (1103228306893) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103228306893 : Int) * 2199023255552 = (1103228306893 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.lo) = q11EdgeS002G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P04.l.hi = N3.frac (1103228308705) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1103228308705 : Int) * 2199023255552 = (1103228308705 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P04LogValue.hi) = q11EdgeS002G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P04.a.lo = N3.frac (1619133215745) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1619133215745 : Int) * 1099511627776 = (1619133215745 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P04AtanValue.lo = q11EdgeS002G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P04.a.hi = N3.frac (1619133215747) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1619133215747 : Int) * 1099511627776 = (1619133215747 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P04AtanValue.hi = q11EdgeS002G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P04_exact : edge (q11EdgeS002G012082X - pinnedEdge 4) q11EdgeS002G012082Y = q11EdgeS002G012082P04 := by
  rw [q11EdgeS002G012082P04U_exact]
  exact q11EdgeS002G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
