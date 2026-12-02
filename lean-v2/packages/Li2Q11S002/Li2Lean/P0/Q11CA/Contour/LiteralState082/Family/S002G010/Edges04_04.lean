/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082P04U : Rat := ((13216390117468892771 : Rat) / 8038669054133645000)
def q11EdgeS002G010082P04LogArgument : Rat := ((176295242831387395214374148844696058441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082P04AtanArgument : Rat := ((13216390117468892771 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082P04U_exact : q11EdgeS002G010082X - pinnedEdge 4 = q11EdgeS002G010082P04U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (24 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (13216390117468892771 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 4) = N3.frac (13216390117468892771) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P04U = N3.frac (13216390117468892771) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13216390117468892771 : Int) * 8038669054133645000 = (13216390117468892771 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 4) = q11EdgeS002G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P04LogArgument_exact : q11EdgeS002G010082P04U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P04LogArgument := by
  have hBridge1 : q11EdgeS002G010082P04U = N3.frac (13216390117468892771) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13216390117468892771 : Int) * (13216390117468892771 : Int) * (64620200161885910767461520986025000000 : Int) = (174672967737129413258374148844696058441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082P04U * q11EdgeS002G010082P04U) = N3.frac (174672967737129413258374148844696058441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04U ^ 2) = (q11EdgeS002G010082P04U * q11EdgeS002G010082P04U) := pow_two q11EdgeS002G010082P04U
  have hBridge8 : (q11EdgeS002G010082P04U ^ 2) = N3.frac (174672967737129413258374148844696058441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((174672967737129413258374148844696058441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P04U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P04LogArgument = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 = (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P04U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P04AtanArgument_exact : q11EdgeS002G010082P04U / q11EdgeS002G010082Y = q11EdgeS002G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P04U = N3.frac (13216390117468892771) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13216390117468892771 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (13216390117468892771 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P04U / q11EdgeS002G010082Y) = N3.frac (13216390117468892771) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P04AtanArgument = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13216390117468892771 : Int) * 1273685634000000000 = (13216390117468892771 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P04U / q11EdgeS002G010082Y) = q11EdgeS002G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P04LogK : Int := 2
def q11EdgeS002G010082P04LogDown : Rat := ((749915153965 : Rat) / 1099511627776)
def q11EdgeS002G010082P04LogUp : Rat := ((374957576983 : Rat) / 549755813888)
def q11EdgeS002G010082P04LogY : Rat := ((-349596473811 : Rat) / 1849426781741)
theorem q11EdgeS002G010082P04LogK_exact : logRed q11EdgeS002G010082P04LogArgument = q11EdgeS002G010082P04LogK := by
  have hBridge1 : q11EdgeS002G010082P04LogArgument = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10427182425401572951097487906239848839 : Int) * 176295242831387395214374148844696058441 + (28447182972633126520511583423897532918 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P04LogArgument.num = (176295242831387395214374148844696058441 : Int) ∧ q11EdgeS002G010082P04LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-10427182425401572951097487906239848839) (28447182972633126520511583423897532918) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 176295242831387395214374148844696058441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (176295242831387395214374148844696058441 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 176295242831387395214374148844696058441 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176295242831387395214374148844696058441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P04LogArgument / pow2z (2 : Int)) = N3.frac (176295242831387395214374148844696058441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (258480800647543643069846083944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258480800647543643069846083944099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (176295242831387395214374148844696058441 : Int) * 3 ≤ (4 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505037474096012386636261889242311824677 rfl
  have hBridge42 : (q11EdgeS002G010082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (258480800647543643069846083944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258480800647543643069846083944099999999 rfl
  have hInt45 : (2 : Int) * 258480800647543643069846083944100000000 ≤ (176295242831387395214374148844696058441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11924127199074899503430278645888175323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 176295242831387395214374148844696058441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G010082P04LogDown_exact : rdn (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK) = q11EdgeS002G010082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogArgument = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176295242831387395214374148844696058441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK) = N3.frac (176295242831387395214374148844696058441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (749915153965 : Int) * 258480800647543643069846083944100000000 ≤ (176295242831387395214374148844696058441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104787224824521579534207087078634857216 rfl
  have hInt18 : (176295242831387395214374148844696058441 : Int) * 1099511627776 < ((749915153965 : Int)+1) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153693575823022063535638996865465142783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK)) = N3.frac (749915153965) 1099511627776 := root129_rdn_cert (749915153965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P04LogDown = N3.frac (749915153965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749915153965 : Int) * 1099511627776 = (749915153965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK)) = q11EdgeS002G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P04LogUp_exact : rup (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK) = q11EdgeS002G010082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogArgument = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176295242831387395214374148844696058441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (176295242831387395214374148844696058441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK) = N3.frac (176295242831387395214374148844696058441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((749915153966 : Int)-1) * 258480800647543643069846083944100000000 < (176295242831387395214374148844696058441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104787224824521579534207087078634857215 rfl
  have hInt18 : (176295242831387395214374148844696058441 : Int) * 1099511627776 ≤ (749915153966 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153693575823022063535638996865465142784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK)) = N3.frac (749915153966) 1099511627776 := root129_rup_cert (749915153966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P04LogUp = N3.frac (374957576983) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (749915153966 : Int) * 549755813888 = (374957576983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P04LogArgument / pow2z q11EdgeS002G010082P04LogK)) = q11EdgeS002G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P04LogY_exact : logCoordinate q11EdgeS002G010082P04LogDown = q11EdgeS002G010082P04LogY := by
  have hBridge1 : q11EdgeS002G010082P04LogDown = N3.frac (749915153965) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((749915153965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349596473811 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P04LogDown - (1 : Rat)) = N3.frac (-349596473811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((749915153965 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849426781741 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P04LogDown + (1 : Rat)) = N3.frac (1849426781741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349596473811 : Int) * 1099511627776 * (1849426781741 : Int) = (-349596473811 : Int) * 1099511627776 * (1849426781741 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P04LogDown - (1 : Rat)) / (q11EdgeS002G010082P04LogDown + (1 : Rat))) = N3.frac (-349596473811) (1849426781741) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P04LogDown = ((q11EdgeS002G010082P04LogDown - (1 : Rat)) / (q11EdgeS002G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P04LogDown = N3.frac (-349596473811) (1849426781741) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt23 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349596473811 : Int) * 1849426781741 = (-349596473811 : Int) * 1849426781741 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P04LogDown = q11EdgeS002G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P04LogH0 : Rat := ((26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596 : Rat) / 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055)
def q11EdgeS002G010082P04LogH1 : Rat := ((7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263 : Rat) / 22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965)
def q11EdgeS002G010082P04LogH2 : Rat := ((451720716282052265512952708617301535304653860748064533408565290605703130016 : Rat) / 2200825168144515597036679024440827763151447238540078140440012188824666144255)
def q11EdgeS002G010082P04LogH3 : Rat := ((18909999407731487866948362987626417742999557976673 : Rat) / 128688949221173865091390731404084347860410557034171)
def q11EdgeS002G010082P04LogH4 : Rat := ((38724132881739363840675380 : Rat) / 338617562681066372648117019)
def q11EdgeS002G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P04LogP1 : Rat := ((122217694501085208863721 : Rat) / 3420379421020872450991081)
def q11EdgeS002G010082P04LogP2 : Rat := ((14937164849160593700751068300746898623949965841 : Rat) / 11698995383743078644671884673098577078219141548561)
def q11EdgeS002G010082P04LogP3 : Rat := ((1825585850247057966050189316379960394979317712592085095407068374154361 : Rat) / 40015003057173010855212345898924141148208131609819602553454767069539384441)
def q11EdgeS002G010082P04LogP4 : Rat := ((223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281 : Rat) / 136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721)
def q11EdgeS002G010082P04LogP5 : Rat := ((27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601 : Rat) / 468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401)
def q11EdgeS002G010082P04LogP6 : Rat := ((3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321 : Rat) / 1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481)
theorem q11EdgeS002G010082P04LogH6_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 6 0 = q11EdgeS002G010082P04LogH6 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P04LogH5_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 5 1 = q11EdgeS002G010082P04LogH5 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3420379421020872450991081 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH6)) = q11EdgeS002G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 5 0 q11EdgeS002G010082P04LogH6 q11EdgeS002G010082P04LogH5 q11EdgeS002G010082P04LogH6_exact hBridge32
theorem q11EdgeS002G010082P04LogH4_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 4 2 = q11EdgeS002G010082P04LogH4 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH4 = N3.frac (38724132881739363840675380) (338617562681066372648117019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37624173631229596960901891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (1 : Int) * (37624173631229596960901891 : Int) = (122217694501085208863721 : Int) * 3420379421020872450991081 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH5) = N3.frac (122217694501085208863721) (37624173631229596960901891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37624173631229596960901891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (338617562681066372648117019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37624173631229596960901891 + (122217694501085208863721 : Int) * 9) * (338617562681066372648117019 : Int) = (38724132881739363840675380 : Int) * 9 * 37624173631229596960901891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH5)) = N3.frac (38724132881739363840675380) (338617562681066372648117019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338617562681066372648117019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338617562681066372648117019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38724132881739363840675380 : Int) * 338617562681066372648117019 = (38724132881739363840675380 : Int) * 338617562681066372648117019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH5)) = q11EdgeS002G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 4 1 q11EdgeS002G010082P04LogH5 q11EdgeS002G010082P04LogH4 q11EdgeS002G010082P04LogH5_exact hBridge32
theorem q11EdgeS002G010082P04LogH3_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 3 3 = q11EdgeS002G010082P04LogH3 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH3 = N3.frac (18909999407731487866948362987626417742999557976673) (128688949221173865091390731404084347860410557034171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH4 = N3.frac (38724132881739363840675380) (338617562681066372648117019) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338617562681066372648117019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (38724132881739363840675380 : Int) * (128688949221173865091390731404084347860410557034171 : Int) = (525863804706649996749687072757225191512335543220 : Int) * 3420379421020872450991081 * 338617562681066372648117019 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH4) = N3.frac (525863804706649996749687072757225191512335543220) (128688949221173865091390731404084347860410557034171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128688949221173865091390731404084347860410557034171 + (525863804706649996749687072757225191512335543220 : Int) * 7) * (128688949221173865091390731404084347860410557034171 : Int) = (18909999407731487866948362987626417742999557976673 : Int) * 7 * 128688949221173865091390731404084347860410557034171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH4)) = N3.frac (18909999407731487866948362987626417742999557976673) (128688949221173865091390731404084347860410557034171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18909999407731487866948362987626417742999557976673 : Int) * 128688949221173865091390731404084347860410557034171 = (18909999407731487866948362987626417742999557976673 : Int) * 128688949221173865091390731404084347860410557034171 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH4)) = q11EdgeS002G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 3 2 q11EdgeS002G010082P04LogH4 q11EdgeS002G010082P04LogH3 q11EdgeS002G010082P04LogH4_exact hBridge32
theorem q11EdgeS002G010082P04LogH2_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 2 4 = q11EdgeS002G010082P04LogH2 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH2 = N3.frac (451720716282052265512952708617301535304653860748064533408565290605703130016) (2200825168144515597036679024440827763151447238540078140440012188824666144255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH3 = N3.frac (18909999407731487866948362987626417742999557976673) (128688949221173865091390731404084347860410557034171) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128688949221173865091390731404084347860410557034171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440165033628903119407335804888165552630289447708015628088002437764933228851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (18909999407731487866948362987626417742999557976673 : Int) * (440165033628903119407335804888165552630289447708015628088002437764933228851 : Int) = (2311136530629829221123380745827196534872882608009781064112570568153980233 : Int) * 3420379421020872450991081 * 128688949221173865091390731404084347860410557034171 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH3) = N3.frac (2311136530629829221123380745827196534872882608009781064112570568153980233) (440165033628903119407335804888165552630289447708015628088002437764933228851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440165033628903119407335804888165552630289447708015628088002437764933228851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2200825168144515597036679024440827763151447238540078140440012188824666144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440165033628903119407335804888165552630289447708015628088002437764933228851 + (2311136530629829221123380745827196534872882608009781064112570568153980233 : Int) * 5) * (2200825168144515597036679024440827763151447238540078140440012188824666144255 : Int) = (451720716282052265512952708617301535304653860748064533408565290605703130016 : Int) * 5 * 440165033628903119407335804888165552630289447708015628088002437764933228851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH3)) = N3.frac (451720716282052265512952708617301535304653860748064533408565290605703130016) (2200825168144515597036679024440827763151447238540078140440012188824666144255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2200825168144515597036679024440827763151447238540078140440012188824666144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2200825168144515597036679024440827763151447238540078140440012188824666144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451720716282052265512952708617301535304653860748064533408565290605703130016 : Int) * 2200825168144515597036679024440827763151447238540078140440012188824666144255 = (451720716282052265512952708617301535304653860748064533408565290605703130016 : Int) * 2200825168144515597036679024440827763151447238540078140440012188824666144255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH3)) = q11EdgeS002G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 2 3 q11EdgeS002G010082P04LogH3 q11EdgeS002G010082P04LogH2 q11EdgeS002G010082P04LogH3_exact hBridge32
theorem q11EdgeS002G010082P04LogH1_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 1 5 = q11EdgeS002G010082P04LogH1 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH1 = N3.frac (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263) (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH2 = N3.frac (451720716282052265512952708617301535304653860748064533408565290605703130016) (2200825168144515597036679024440827763151447238540078140440012188824666144255) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2200825168144515597036679024440827763151447238540078140440012188824666144255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (451720716282052265512952708617301535304653860748064533408565290605703130016 : Int) * (7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655 : Int) = (55208264502371250944730622097540121660371340985321684792198699245901834284056323361566916488549536 : Int) * 3420379421020872450991081 * 2200825168144515597036679024440827763151447238540078140440012188824666144255 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH2) = N3.frac (55208264502371250944730622097540121660371340985321684792198699245901834284056323361566916488549536) (7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655 + (55208264502371250944730622097540121660371340985321684792198699245901834284056323361566916488549536 : Int) * 3) * (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 : Int) = (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263 : Int) * 3 * 7527657114386302517579819520422966206819071080736591800538930910247020572921280499330194221664389655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH2)) = N3.frac (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263) (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263 : Int) * 22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 = (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263 : Int) * 22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH2)) = q11EdgeS002G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 1 4 q11EdgeS002G010082P04LogH2 q11EdgeS002G010082P04LogH1 q11EdgeS002G010082P04LogH2_exact hBridge32
theorem q11EdgeS002G010082P04LogH0_exact : hsum (q11EdgeS002G010082P04LogY ^ 2) 0 6 = q11EdgeS002G010082P04LogH0 := by
  have hBridge1 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt2 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge6 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge8 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P04LogH0 = N3.frac (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596) (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P04LogH1 = N3.frac (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263) (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965) := rfl
  have hInt19 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122217694501085208863721 : Int) * (7693281907893416270414011386715586571800185103692556854915527007984726075773449469414894971130038263 : Int) * (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) = (313418392643214502005446457810906586995930838421443673425260791118074793570946096647650090592027228238325746474240494185541 : Int) * 3420379421020872450991081 * 22582971343158907552739458561268898620457213242209775401616792730741061718763841497990582664993168965 := rfl
  have hBridge23 : ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH1) = N3.frac (313418392643214502005446457810906586995930838421443673425260791118074793570946096647650090592027228238325746474240494185541) (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 + (313418392643214502005446457810906586995930838421443673425260791118074793570946096647650090592027228238325746474240494185541 : Int) * 1) * (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) = (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596 : Int) * 1 * 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH1)) = N3.frac (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596) (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596 : Int) * 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 = (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596 : Int) * 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P04LogY ^ 2) * q11EdgeS002G010082P04LogH1)) = q11EdgeS002G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 0 5 q11EdgeS002G010082P04LogH1 q11EdgeS002G010082P04LogH0 q11EdgeS002G010082P04LogH1_exact hBridge32
theorem q11EdgeS002G010082P04LogP0_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P04LogP0 := by
  have hBridge1 : q11EdgeS002G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P04LogP1_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P04LogP1 := by
  have hBridge1 : q11EdgeS002G010082P04LogP1 = N3.frac (122217694501085208863721) (3420379421020872450991081) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122217694501085208863721 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP0 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122217694501085208863721 : Int) * 3420379421020872450991081 = (122217694501085208863721 : Int) * 3420379421020872450991081 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP0 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 0 q11EdgeS002G010082P04LogP0 q11EdgeS002G010082P04LogP1 q11EdgeS002G010082P04LogP0_exact hBridge19
theorem q11EdgeS002G010082P04LogP2_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P04LogP2 := by
  have hBridge1 : q11EdgeS002G010082P04LogP2 = N3.frac (14937164849160593700751068300746898623949965841) (11698995383743078644671884673098577078219141548561) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP1 = N3.frac (122217694501085208863721) (3420379421020872450991081) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11698995383743078644671884673098577078219141548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122217694501085208863721 : Int) * (122217694501085208863721 : Int) * (11698995383743078644671884673098577078219141548561 : Int) = (14937164849160593700751068300746898623949965841 : Int) * 3420379421020872450991081 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP1 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (14937164849160593700751068300746898623949965841) (11698995383743078644671884673098577078219141548561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11698995383743078644671884673098577078219141548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11698995383743078644671884673098577078219141548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14937164849160593700751068300746898623949965841 : Int) * 11698995383743078644671884673098577078219141548561 = (14937164849160593700751068300746898623949965841 : Int) * 11698995383743078644671884673098577078219141548561 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP1 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 1 q11EdgeS002G010082P04LogP1 q11EdgeS002G010082P04LogP2 q11EdgeS002G010082P04LogP1_exact hBridge19
theorem q11EdgeS002G010082P04LogP3_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P04LogP3 := by
  have hBridge1 : q11EdgeS002G010082P04LogP3 = N3.frac (1825585850247057966050189316379960394979317712592085095407068374154361) (40015003057173010855212345898924141148208131609819602553454767069539384441) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP2 = N3.frac (14937164849160593700751068300746898623949965841) (11698995383743078644671884673098577078219141548561) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (11698995383743078644671884673098577078219141548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40015003057173010855212345898924141148208131609819602553454767069539384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14937164849160593700751068300746898623949965841 : Int) * (122217694501085208863721 : Int) * (40015003057173010855212345898924141148208131609819602553454767069539384441 : Int) = (1825585850247057966050189316379960394979317712592085095407068374154361 : Int) * 11698995383743078644671884673098577078219141548561 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP2 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (1825585850247057966050189316379960394979317712592085095407068374154361) (40015003057173010855212345898924141148208131609819602553454767069539384441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40015003057173010855212345898924141148208131609819602553454767069539384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40015003057173010855212345898924141148208131609819602553454767069539384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1825585850247057966050189316379960394979317712592085095407068374154361 : Int) * 40015003057173010855212345898924141148208131609819602553454767069539384441 = (1825585850247057966050189316379960394979317712592085095407068374154361 : Int) * 40015003057173010855212345898924141148208131609819602553454767069539384441 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP2 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 2 q11EdgeS002G010082P04LogP2 q11EdgeS002G010082P04LogP3 q11EdgeS002G010082P04LogP2_exact hBridge19
theorem q11EdgeS002G010082P04LogP4_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P04LogP4 := by
  have hBridge1 : q11EdgeS002G010082P04LogP4 = N3.frac (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281) (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP3 = N3.frac (1825585850247057966050189316379960394979317712592085095407068374154361) (40015003057173010855212345898924141148208131609819602553454767069539384441) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (40015003057173010855212345898924141148208131609819602553454767069539384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1825585850247057966050189316379960394979317712592085095407068374154361 : Int) * (122217694501085208863721 : Int) * (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 : Int) = (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281 : Int) * 40015003057173010855212345898924141148208131609819602553454767069539384441 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP3 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281) (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281 : Int) * 136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 = (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281 : Int) * 136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP3 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 3 q11EdgeS002G010082P04LogP3 q11EdgeS002G010082P04LogP4 q11EdgeS002G010082P04LogP3_exact hBridge19
theorem q11EdgeS002G010082P04LogP5_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P04LogP5 := by
  have hBridge1 : q11EdgeS002G010082P04LogP5 = N3.frac (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601) (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP4 = N3.frac (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281) (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (223118893730998821964685154978950392818167216609348747036642341212974233086982308985066837281 : Int) * (122217694501085208863721 : Int) * (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 : Int) = (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601 : Int) * 136866492988841863955996718553144840123983110558847123646162380186309464962205099987821713121170721 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP4 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601) (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601 : Int) * 468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 = (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601 : Int) * 468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP4 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 4 q11EdgeS002G010082P04LogP4 q11EdgeS002G010082P04LogP5 q11EdgeS002G010082P04LogP4_exact hBridge19
theorem q11EdgeS002G010082P04LogP6_exact : (q11EdgeS002G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P04LogP6 := by
  have hBridge1 : q11EdgeS002G010082P04LogP6 = N3.frac (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321) (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481) := rfl
  have hBridge2 : q11EdgeS002G010082P04LogP5 = N3.frac (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601) (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401) := rfl
  have hBridge3 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hInt4 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge8 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge10 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge9.trans hBridge8
  have hInt11 : (468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27269076791435309803880283841721198593929978470940140853384538596249493956855404702792679254580981965742953211182601 : Int) * (122217694501085208863721 : Int) * (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 : Int) = (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321 : Int) * 468135336046332233265603558783908233071944691745663683775277604655352148016928859688970886860066015553198852077379449339401 * 3420379421020872450991081 := rfl
  have hBridge15 : (q11EdgeS002G010082P04LogP5 * (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321) (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321 : Int) * 1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 = (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321 : Int) * 1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 := rfl
  have hBridge19 : (q11EdgeS002G010082P04LogP5 * (q11EdgeS002G010082P04LogY ^ 2)) = q11EdgeS002G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04LogY ^ 2) 5 q11EdgeS002G010082P04LogP5 q11EdgeS002G010082P04LogP6 q11EdgeS002G010082P04LogP5_exact hBridge19
def q11EdgeS002G010082P04LogPositive : QI := ⟨((1103506205195 : Rat) / 1099511627776), ((68969137937 : Rat) / 68719476736)⟩
theorem q11EdgeS002G010082P04LogPositive_exact : logPos q11EdgeS002G010082P04LogArgument q11EdgeS002G010082P04LogK = q11EdgeS002G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P04LogArgument q11EdgeS002G010082P04LogK q11EdgeS002G010082P04LogDown q11EdgeS002G010082P04LogUp q11EdgeS002G010082P04LogY q11EdgeS002G010082P04LogH0 q11EdgeS002G010082P04LogP6 q11EdgeS002G010082P04LogPositive
    q11EdgeS002G010082P04LogDown_exact q11EdgeS002G010082P04LogUp_exact q11EdgeS002G010082P04LogY_exact q11EdgeS002G010082P04LogH0_exact q11EdgeS002G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04LogDown = N3.frac (749915153965) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P04LogUp = N3.frac (374957576983) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082P04LogY = N3.frac (-349596473811) (1849426781741) := rfl
  have hBridge7 : q11EdgeS002G010082P04LogH0 = N3.frac (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596) (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055) := rfl
  have hBridge8 : q11EdgeS002G010082P04LogP6 = N3.frac (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321) (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (749915153965 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749915153964 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849426781741 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849426781740 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349596473811 : Int) * 1 < (0 : Int) * 1849426781741 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349596473810 rfl
  have hBridge16 : q11EdgeS002G010082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P04LogY) = N3.frac (349596473811) (1849426781741) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349596473811) (1849426781741))
  have hInt18 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349596473811 : Int) * (26060861875191487331613642190925859405952888884432946281065529047162442934502033379541048867895658083664262610730110207852596 : Int) * (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) = (-9110785416042469151536606934570336869655877136386455510134095070711184765214422100696970113744755629926343830708735460868683844062363356 : Int) * 1849426781741 * 25747443482548272829608195733114952818956958046011502607640268256044368140931087282893398777303630855425936864255869713667055 := rfl
  have hBridge22 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0) = N3.frac (-9110785416042469151536606934570336869655877136386455510134095070711184765214422100696970113744755629926343830708735460868683844062363356) (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9110785416042469151536606934570336869655877136386455510134095070711184765214422100696970113744755629926343830708735460868683844062363356 : Int) * (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) = (-18221570832084938303073213869140673739311754272772911020268190141422369530428844201393940227489511259852687661417470921737367688124726712 : Int) * 1 * 47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) = N3.frac (-18221570832084938303073213869140673739311754272772911020268190141422369530428844201393940227489511259852687661417470921737367688124726712) (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2961303031535764321627772253444518016277339178557576731579150959065789513624778522721050121290720129190054839025173108345302979843452929188618843681943049579421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349596473811 : Int) * (3332763696622273553963049650197714338111352881691936197430207772453988624585655814368919279908681422568482757815129415935264838581855318321 : Int) * (2961303031535764321627772253444518016277339178557576731579150959065789513624778522721050121290720129190054839025173108345302979843452929188618843681943049579421 : Int) = (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 1849426781741 * 1601200469665565405049462343815203149429398062139553697494413902521739687004223939942459491070470037876474624792786220269321595069886482433192882481 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) = N3.frac (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331) (2961303031535764321627772253444518016277339178557576731579150959065789513624778522721050121290720129190054839025173108345302979843452929188618843681943049579421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849426781741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349596473811 : Int) * (-349596473811 : Int) * (3420379421020872450991081 : Int) = (122217694501085208863721 : Int) * 1849426781741 * 1849426781741 := rfl
  have hBridge37 : (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) = N3.frac (122217694501085208863721) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P04LogY ^ 2) = (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogY) := pow_two q11EdgeS002G010082P04LogY
  have hBridge39 : (q11EdgeS002G010082P04LogY ^ 2) = N3.frac (122217694501085208863721) (3420379421020872450991081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3420379421020872450991081 - (122217694501085208863721 : Int) * 1) * (3420379421020872450991081 : Int) = (3298161726519787242127360 : Int) * 1 * 3420379421020872450991081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2)) = N3.frac (3298161726519787242127360) (3420379421020872450991081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2961303031535764321627772253444518016277339178557576731579150959065789513624778522721050121290720129190054839025173108345302979843452929188618843681943049579421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3420379421020872450991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2855489148137602294477836013946722810698737011454256926249866510651530846373575420536402797860485396037235244433486022064500283473498377764641934941236242677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3298161726519787242127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 3420379421020872450991081 * (2855489148137602294477836013946722810698737011454256926249866510651530846373575420536402797860485396037235244433486022064500283473498377764641934941236242677760 : Int) = (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 2961303031535764321627772253444518016277339178557576731579150959065789513624778522721050121290720129190054839025173108345302979843452929188618843681943049579421 * (3298161726519787242127360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))) = N3.frac (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331) (2855489148137602294477836013946722810698737011454256926249866510651530846373575420536402797860485396037235244433486022064500283473498377764641934941236242677760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2855489148137602294477836013946722810698737011454256926249866510651530846373575420536402797860485396037235244433486022064500283473498377764641934941236242677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * (1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 : Int) = (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 1 * 2855489148137602294477836013946722810698737011454256926249866510651530846373575420536402797860485396037235244433486022064500283473498377764641934941236242677760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2)))) = N3.frac (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331) (1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G010082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((374957576983 : Int) * 1099511627776 - (749915153965 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (749915153965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (749915153965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (749915153965 : Int) = (1 : Int) * 1099511627776 * (749915153965 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) / q11EdgeS002G010082P04LogDown) = N3.frac (1) (749915153965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18221570832084938303073213869140673739311754272772911020268190141422369530428844201393940227489511259852687661417470921737367688124726712 : Int) * 1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 - (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755) * (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) = (-6009768764361532434459585923388639639292168842904554441539862607907393425950182937691215119449451976594784828799491624927999696268001107466034367922561344708673 : Int) * 47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 * 1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) = N3.frac (-6009768764361532434459585923388639639292168842904554441539862607907393425950182937691215119449451976594784828799491624927999696268001107466034367922561344708673) (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6009768764361532434459585923388639639292168842904554441539862607907393425950182937691215119449451976594784828799491624927999696268001107466034367922561344708673 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) * (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Int) = (1503205109529548356266634165257432863427943075575470797776206136368885632681287537632294733764264100494862538350456186966178272421720223866371094642628048664835657853166681487 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogK : Rat) * L2.lo)) = N3.frac (1503205109529548356266634165257432863427943075575470797776206136368885632681287537632294733764264100494862538350456186966178272421720223866371094642628048664835657853166681487) (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18221570832084938303073213869140673739311754272772911020268190141422369530428844201393940227489511259852687661417470921737367688124726712 : Int) * 1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 + (1165122436384460205667321182297037951575604776906194354214792557022999481397451133634283766530968323416504806796521946437588540212630725171198544991331 : Int) * 47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755) * (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) = (-6009768738728838834001461398707573628757333908241249349603586815181957171444194346947290179495209112913481713636385875404516874641053222788158414156193354899391 : Int) * 47618011537987537516940317092652395333168622735434209068715770759014058341790011888861510543481998366544657262640586301316252692227242755 * 1427744574068801147238918006973361405349368505727128463124933255325765423186787710268201398930242698018617622216743011032250141736749188882320967470618121338880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) = N3.frac (-6009768738728838834001461398707573628757333908241249349603586815181957171444194346947290179495209112913481713636385875404516874641053222788158414156193354899391) (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749915153965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6009768738728838834001461398707573628757333908241249349603586815181957171444194346947290179495209112913481713636385875404516874641053222788158414156193354899391 : Int) * 749915153965 + (1 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) * (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) = (-6009768738707896211050425788053792461868700375840402270312496691579037660186143942822390432560208908169042482256004719721540086082571926704560286946416413794239 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 * 749915153965 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) / q11EdgeS002G010082P04LogDown)) = N3.frac (-6009768738707896211050425788053792461868700375840402270312496691579037660186143942822390432560208908169042482256004719721540086082571926704560286946416413794239) (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6009768738707896211050425788053792461868700375840402270312496691579037660186143942822390432560208908169042482256004719721540086082571926704560286946416413794239 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680) * (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Int) = (1503205111976069755139064062180913927524653725372678260291565254206252937669460786541862712260753854032197245354998751793417232485101183091471000047134103835833760163762537073 : Int) * 15705190314756812619628098076706975458843053562998413094374265808583419655054664812950215388232669678204793844384173121354751559104241077705530642176799334727680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) / q11EdgeS002G010082P04LogDown)) + ((q11EdgeS002G010082P04LogK : Rat) * L2.hi)) = N3.frac (1503205111976069755139064062180913927524653725372678260291565254206252937669460786541862712260753854032197245354998751793417232485101183091471000047134103835833760163762537073) (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103506205195 : Int) * 1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 ≤ (1503205109529548356266634165257432863427943075575470797776206136368885632681287537632294733764264100494862538350456186966178272421720223866371094642628048664835657853166681487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1193340356313649549810777578104903005671917949049950612859890774200954841450967663542280091611330710950505075835995880674571184474609725593828624059559857663095558019494182912 rfl
  have hInt115 : (1503205109529548356266634165257432863427943075575470797776206136368885632681287537632294733764264100494862538350456186966178272421720223866371094642628048664835657853166681487 : Int) * 1099511627776 < ((1103506205195 : Int)+1) * 1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304423307431926604862617395335932514008396454769935889823201897058297673870255100754272126657318359618036817587482543526893617228294124742773648181727310336904441980505817087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogK : Rat) * L2.lo))) = N3.frac (1103506205195) 1099511627776 := root129_rdn_cert (1103506205195 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103506206992 : Int)-1) * 1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 < (1503205111976069755139064062180913927524653725372678260291565254206252937669460786541862712260753854032197245354998751793417232485101183091471000047134103835833760163762537073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188525932300842691177964579651227305629510097970798848592575538532050661792388044535710095057537656953888966744259217857241933653175108588220125020391627793331465861776539647 rfl
  have hInt119 : (1503205111976069755139064062180913927524653725372678260291565254206252937669460786541862712260753854032197245354998751793417232485101183091471000047134103835833760163762537073 : Int) * 1099511627776 ≤ (1103506206992 : Int) * 1497763663745576154673394973440835519680314403819886502683092671259252515321222764296552218268649070568541893423478424201464801702903850336602272241287168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 309237731444733463495430393789608214050804305849087654090517132727201853528834719760842123211111413614652926679219206344222868049728741748382147220895540206668534138223460352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) / q11EdgeS002G010082P04LogDown)) + ((q11EdgeS002G010082P04LogK : Rat) * L2.hi))) = N3.frac (1103506206992) 1099511627776 := root129_rup_cert (1103506206992 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P04LogPositive.lo = N3.frac (1103506205195) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082P04LogPositive.hi = N3.frac (68969137937) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103506205195 : Int) * 1099511627776 = (1103506205195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogK : Rat) * L2.lo))) = q11EdgeS002G010082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103506206992 : Int) * 68719476736 = (68969137937 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P04LogY * q11EdgeS002G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P04LogY) * q11EdgeS002G010082P04LogP6) / ((1 : Rat) - (q11EdgeS002G010082P04LogY ^ 2))))) + ((q11EdgeS002G010082P04LogUp - q11EdgeS002G010082P04LogDown) / q11EdgeS002G010082P04LogDown)) + ((q11EdgeS002G010082P04LogK : Rat) * L2.hi))) = q11EdgeS002G010082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P04LogValue : QI := ⟨((1103506205195 : Rat) / 1099511627776), ((68969137937 : Rat) / 68719476736)⟩
theorem q11EdgeS002G010082P04LogValue_exact : logI q11EdgeS002G010082P04LogArgument = q11EdgeS002G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P04LogArgument q11EdgeS002G010082P04LogK q11EdgeS002G010082P04LogPositive q11EdgeS002G010082P04LogValue q11EdgeS002G010082P04LogK_exact q11EdgeS002G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04LogArgument = N3.frac (176295242831387395214374148844696058441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (176295242831387395214374148844696058441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176295242831387395214374148844696058440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P04LogPositive.lo = N3.frac (1103506205195) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P04LogPositive.hi = N3.frac (68969137937) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G010082P04LogValue.lo = N3.frac (1103506205195) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P04LogValue.hi = N3.frac (68969137937) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1103506205195 : Int) * 1099511627776 = (1103506205195 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P04LogPositive.lo = q11EdgeS002G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (68969137937 : Int) * 68719476736 = (68969137937 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G010082P04LogPositive.hi = q11EdgeS002G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P04AtanMagnitude : Rat := ((13216390117468892771 : Rat) / 1273685634000000000)
def q11EdgeS002G010082P04AtanReduced : Rat := ((1273685634000000000 : Rat) / 13216390117468892771)
def q11EdgeS002G010082P04AtanRatio : Rat := ((1273685634000000000 : Rat) / 13216390117468892771)
def q11EdgeS002G010082P04AtanDown : Rat := ((105961775663 : Rat) / 1099511627776)
def q11EdgeS002G010082P04AtanUp : Rat := ((6622610979 : Rat) / 68719476736)
def q11EdgeS002G010082P04AtanIndex : Nat := 0
theorem q11EdgeS002G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P04AtanArgument = q11EdgeS002G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P04AtanArgument = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (13216390117468892771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13216390117468892771 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P04AtanMagnitude = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13216390117468892771 : Int) * 1273685634000000000 = (13216390117468892771 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P04AtanArgument = q11EdgeS002G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P04AtanMagnitude = q11EdgeS002G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P04AtanMagnitude = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (13216390117468892771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942704483468892770 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (13216390117468892771 : Int) = (1273685634000000000 : Int) * 1 * (13216390117468892771 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P04AtanMagnitude) = N3.frac (1273685634000000000) (13216390117468892771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P04AtanReduced = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hInt14 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 13216390117468892771 = (1273685634000000000 : Int) * 13216390117468892771 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P04AtanMagnitude) = q11EdgeS002G010082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P04AtanIndex_exact : atIdx q11EdgeS002G010082P04AtanReduced = q11EdgeS002G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P04AtanReduced = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (13216390117468892771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13216390117468892770 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1273685634000000000 : Int) * 8 < (1 : Int) * 13216390117468892771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3026905045468892770 rfl
  have hBridge13 : q11EdgeS002G010082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P04AtanIndex]
theorem q11EdgeS002G010082P04AtanRatio_exact : (q11EdgeS002G010082P04AtanReduced - (q11EdgeS002G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P04AtanReduced * ((q11EdgeS002G010082P04AtanIndex : Rat) / 4)) = q11EdgeS002G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P04AtanReduced = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 1 - (0 : Int) * 13216390117468892771) * (13216390117468892771 : Int) = (1273685634000000000 : Int) * 13216390117468892771 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P04AtanReduced - ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273685634000000000) (13216390117468892771) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13216390117468892771 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P04AtanReduced * ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P04AtanReduced * ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1273685634000000000 : Int) * 1 * (13216390117468892771 : Int) = (1273685634000000000 : Int) * 13216390117468892771 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P04AtanReduced - ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P04AtanReduced * ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1273685634000000000) (13216390117468892771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P04AtanRatio = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hInt35 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13216390117468892771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1273685634000000000 : Int) * 13216390117468892771 = (1273685634000000000 : Int) * 13216390117468892771 := rfl
  have hBridge38 : ((q11EdgeS002G010082P04AtanReduced - ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P04AtanReduced * ((q11EdgeS002G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P04AtanDown_exact : rdn q11EdgeS002G010082P04AtanRatio = q11EdgeS002G010082P04AtanDown := by
  have hBridge1 : q11EdgeS002G010082P04AtanRatio = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hInt2 : 0 < (13216390117468892771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105961775663 : Int) * 13216390117468892771 ≤ (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12317536802295567827 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 < ((105961775663 : Int)+1) * 13216390117468892771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898853315173324943 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P04AtanRatio) = N3.frac (105961775663) 1099511627776 := root129_rdn_cert (105961775663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105961775663 : Int) * 1099511627776 = (105961775663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P04AtanRatio) = q11EdgeS002G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P04AtanUp_exact : rup q11EdgeS002G010082P04AtanRatio = q11EdgeS002G010082P04AtanUp := by
  have hBridge1 : q11EdgeS002G010082P04AtanRatio = N3.frac (1273685634000000000) (13216390117468892771) := rfl
  have hInt2 : 0 < (13216390117468892771 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105961775664 : Int)-1) * 13216390117468892771 < (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12317536802295567826 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 ≤ (105961775664 : Int) * 13216390117468892771 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898853315173324944 rfl
  have hBridge5 : (rup q11EdgeS002G010082P04AtanRatio) = N3.frac (105961775664) 1099511627776 := root129_rup_cert (105961775664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P04AtanUp = N3.frac (6622610979) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105961775664 : Int) * 68719476736 = (6622610979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P04AtanRatio) = q11EdgeS002G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P04AtanH0 : Rat := ((8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G010082P04AtanH1 : Rat := ((2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G010082P04AtanH2 : Rat := ((1216360497962754260862067638647008550881833072768426620438406713797871487013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G010082P04AtanH3 : Rat := ((143651429667465883366527333869455697788783258100479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G010082P04AtanH4 : Rat := ((13197132934646017469961815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P04AtanP1 : Rat := ((11227897901655939089569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G010082P04AtanP2 : Rat := ((126065691290009840055341508278562608604605761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G010082P04AtanP3 : Rat := ((1415452710705906880197370312269999253964353196792478449370512407009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G010082P04AtanP4 : Rat := ((15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G010082P04AtanP5 : Rat := ((178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G010082P04AtanP6 : Rat := ((2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G010082P04AtanH6_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 6 0 = q11EdgeS002G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P04AtanH5_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 5 1 = q11EdgeS002G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11227897901655939089569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH6)) = q11EdgeS002G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 5 0 q11EdgeS002G010082P04AtanH6 q11EdgeS002G010082P04AtanH5 q11EdgeS002G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e882ef45ec281a4f : q11EdgeS002G010082P04AtanH4 = N3.frac (13197132934646017469961815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanH4_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 4 2 = q11EdgeS002G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH4 = N3.frac (13197132934646017469961815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e882ef45ec281a4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11227897901655939089569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11227897901655939089569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH5) = N3.frac (-11227897901655939089569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11227897901655939089569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13197132934646017469961815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH5)) = N3.frac (13197132934646017469961815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13197132934646017469961815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13197132934646017469961815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH5)) = q11EdgeS002G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 4 1 q11EdgeS002G010082P04AtanH5 q11EdgeS002G010082P04AtanH4 q11EdgeS002G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4282f561d3122ef7 : q11EdgeS002G010082P04AtanH3 = N3.frac (143651429667465883366527333869455697788783258100479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanH3_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 3 3 = q11EdgeS002G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH3 = N3.frac (143651429667465883366527333869455697788783258100479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4282f561d3122ef7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH4 = N3.frac (13197132934646017469961815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e882ef45ec281a4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11227897901655939089569 : Int) * (13197132934646017469961815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-148176061184786505091066367065188736736294807735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH4) = N3.frac (-148176061184786505091066367065188736736294807735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-148176061184786505091066367065188736736294807735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143651429667465883366527333869455697788783258100479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH4)) = N3.frac (143651429667465883366527333869455697788783258100479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143651429667465883366527333869455697788783258100479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143651429667465883366527333869455697788783258100479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH4)) = q11EdgeS002G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 3 2 q11EdgeS002G010082P04AtanH4 q11EdgeS002G010082P04AtanH3 q11EdgeS002G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_610ab642f3b53e2f : q11EdgeS002G010082P04AtanH2 = N3.frac (1216360497962754260862067638647008550881833072768426620438406713797871487013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanH2_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 2 4 = q11EdgeS002G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH2 = N3.frac (1216360497962754260862067638647008550881833072768426620438406713797871487013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610ab642f3b53e2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH3 = N3.frac (143651429667465883366527333869455697788783258100479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4282f561d3122ef7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11227897901655939089569 : Int) * (143651429667465883366527333869455697788783258100479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1612903585733215907831505873566796117322653553275463507973276739582803551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH3) = N3.frac (-1612903585733215907831505873566796117322653553275463507973276739582803551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1612903585733215907831505873566796117322653553275463507973276739582803551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216360497962754260862067638647008550881833072768426620438406713797871487013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH3)) = N3.frac (1216360497962754260862067638647008550881833072768426620438406713797871487013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216360497962754260862067638647008550881833072768426620438406713797871487013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216360497962754260862067638647008550881833072768426620438406713797871487013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH3)) = q11EdgeS002G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 2 3 q11EdgeS002G010082P04AtanH3 q11EdgeS002G010082P04AtanH2 q11EdgeS002G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_09f7044bbe02d21c : q11EdgeS002G010082P04AtanH1 = N3.frac (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanH1_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 1 5 = q11EdgeS002G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH1 = N3.frac (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09f7044bbe02d21c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH2 = N3.frac (1216360497962754260862067638647008550881833072768426620438406713797871487013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_610ab642f3b53e2f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11227897901655939089569 : Int) * (1216360497962754260862067638647008550881833072768426620438406713797871487013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13657171482733181739333400199626313964356201724599785108546465925414381034790524433194371427267397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH2) = N3.frac (-13657171482733181739333400199626313964356201724599785108546465925414381034790524433194371427267397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13657171482733181739333400199626313964356201724599785108546465925414381034790524433194371427267397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH2)) = N3.frac (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH2)) = q11EdgeS002G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 1 4 q11EdgeS002G010082P04AtanH2 q11EdgeS002G010082P04AtanH1 q11EdgeS002G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_943e47cef5a8a3a5 : q11EdgeS002G010082P04AtanH0 = N3.frac (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanH0_exact : hsum (-q11EdgeS002G010082P04AtanDown ^ 2) 0 6 = q11EdgeS002G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge8 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (-11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P04AtanH0 = N3.frac (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_943e47cef5a8a3a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P04AtanH1 = N3.frac (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_09f7044bbe02d21c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11227897901655939089569 : Int) * (2453407855005917963426916670426206378401767521597334164180286591109249402241849310843326838984477883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27546612907127144758893287438817665731518211929480036522612378118163863382866464194297562059796246080479204662097836502427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH1) = N3.frac (-27546612907127144758893287438817665731518211929480036522612378118163863382866464194297562059796246080479204662097836502427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27546612907127144758893287438817665731518211929480036522612378118163863382866464194297562059796246080479204662097836502427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH1)) = N3.frac (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P04AtanDown ^ 2)) * q11EdgeS002G010082P04AtanH1)) = q11EdgeS002G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P04AtanDown ^ 2) 0 5 q11EdgeS002G010082P04AtanH1 q11EdgeS002G010082P04AtanH0 q11EdgeS002G010082P04AtanH1_exact hBridge33
theorem q11EdgeS002G010082P04AtanP0_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cf96fd9687de659 : q11EdgeS002G010082P04AtanP1 = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP1_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP1 = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cf96fd9687de659
  have hBridge2 : q11EdgeS002G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP0 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11227897901655939089569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11227897901655939089569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP0 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 0 q11EdgeS002G010082P04AtanP0 q11EdgeS002G010082P04AtanP1 q11EdgeS002G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2581f4585d9273d3 : q11EdgeS002G010082P04AtanP2 = N3.frac (126065691290009840055341508278562608604605761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP2_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP2 = N3.frac (126065691290009840055341508278562608604605761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2581f4585d9273d3
  have hBridge2 : q11EdgeS002G010082P04AtanP1 = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6cf96fd9687de659
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11227897901655939089569 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (126065691290009840055341508278562608604605761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP1 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (126065691290009840055341508278562608604605761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126065691290009840055341508278562608604605761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (126065691290009840055341508278562608604605761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP1 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 1 q11EdgeS002G010082P04AtanP1 q11EdgeS002G010082P04AtanP2 q11EdgeS002G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_58ee8c7ddec458ae : q11EdgeS002G010082P04AtanP3 = N3.frac (1415452710705906880197370312269999253964353196792478449370512407009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP3_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP3 = N3.frac (1415452710705906880197370312269999253964353196792478449370512407009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58ee8c7ddec458ae
  have hBridge2 : q11EdgeS002G010082P04AtanP2 = N3.frac (126065691290009840055341508278562608604605761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2581f4585d9273d3
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126065691290009840055341508278562608604605761 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1415452710705906880197370312269999253964353196792478449370512407009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP2 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (1415452710705906880197370312269999253964353196792478449370512407009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1415452710705906880197370312269999253964353196792478449370512407009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1415452710705906880197370312269999253964353196792478449370512407009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP2 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 2 q11EdgeS002G010082P04AtanP2 q11EdgeS002G010082P04AtanP3 q11EdgeS002G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3655343295ec6882 : q11EdgeS002G010082P04AtanP4 = N3.frac (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP4_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP4 = N3.frac (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3655343295ec6882
  have hBridge2 : q11EdgeS002G010082P04AtanP3 = N3.frac (1415452710705906880197370312269999253964353196792478449370512407009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58ee8c7ddec458ae
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1415452710705906880197370312269999253964353196792478449370512407009 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP3 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP3 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 3 q11EdgeS002G010082P04AtanP3 q11EdgeS002G010082P04AtanP4 q11EdgeS002G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72bbe3be95051f38 : q11EdgeS002G010082P04AtanP5 = N3.frac (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP5_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP5 = N3.frac (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72bbe3be95051f38
  have hBridge2 : q11EdgeS002G010082P04AtanP4 = N3.frac (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3655343295ec6882
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15892558520428062850857918293163195406516259727446595764158924031057955557517502234389121 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP4 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP4 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 4 q11EdgeS002G010082P04AtanP4 q11EdgeS002G010082P04AtanP5 q11EdgeS002G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2e61eb52205201c7 : q11EdgeS002G010082P04AtanP6 = N3.frac (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanP6_exact : (q11EdgeS002G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P04AtanP6 = N3.frac (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e61eb52205201c7
  have hBridge2 : q11EdgeS002G010082P04AtanP5 = N3.frac (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72bbe3be95051f38
  have hBridge3 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105961775663 : Int) * (105961775663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11227897901655939089569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P04AtanDown ^ 2) = (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanDown) := pow_two q11EdgeS002G010082P04AtanDown
  have hBridge10 : (q11EdgeS002G010082P04AtanDown ^ 2) = N3.frac (11227897901655939089569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178440024463458462871455334087586597911068811148257582925611934265344854483560838956532915922543144271618178849 : Int) * (11227897901655939089569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P04AtanP5 * (q11EdgeS002G010082P04AtanDown ^ 2)) = N3.frac (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P04AtanP5 * (q11EdgeS002G010082P04AtanDown ^ 2)) = q11EdgeS002G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P04AtanDown ^ 2) 5 q11EdgeS002G010082P04AtanP5 q11EdgeS002G010082P04AtanP6 q11EdgeS002G010082P04AtanP5_exact hBridge19
def q11EdgeS002G010082P04AtanSeries : QI := ⟨((14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Rat) / (45045 * 2 ^ 520)), ((14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G010082P04AtanShifted : QI := ⟨((14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Rat) / (45045 * 2 ^ 520)), ((14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G010082P04AtanPositive : QI := ⟨((4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G010082P04AtanValue : QI := ⟨((810736637265 : Rat) / 549755813888), ((405368318633 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fae1ec10dbbb2284 : q11EdgeS002G010082P04AtanSeries.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aafb5d8b8dd2881 : q11EdgeS002G010082P04AtanSeries.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanSeries_exact : atser q11EdgeS002G010082P04AtanRatio = q11EdgeS002G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P04AtanRatio q11EdgeS002G010082P04AtanDown q11EdgeS002G010082P04AtanUp q11EdgeS002G010082P04AtanH0 q11EdgeS002G010082P04AtanP6 q11EdgeS002G010082P04AtanSeries
    q11EdgeS002G010082P04AtanDown_exact q11EdgeS002G010082P04AtanUp_exact q11EdgeS002G010082P04AtanH0_exact q11EdgeS002G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04AtanDown = N3.frac (105961775663) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P04AtanUp = N3.frac (6622610979) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G010082P04AtanH0 = N3.frac (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_943e47cef5a8a3a5
  have hBridge7 : q11EdgeS002G010082P04AtanP6 = N3.frac (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2e61eb52205201c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105961775663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105961775663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (105961775663 : Int) * (8919949214664011118398866643551618478820912360223779435435622292295180146905488275197423587055881339844925286223472228045413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (945173657609580976047518439037470382813386832267015961015622202014983692102570732279946205167200049177395836387807628713058829282183819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) = N3.frac (945173657609580976047518439037470382813386832267015961015622202014983692102570732279946205167200049177395836387807628713058829282183819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105961775663 : Int) * (2003506376244699713664330810262217914160880773696319268350110952303341880311334561443620641306501676984255697948777541829602872326081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) = N3.frac (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat)) = N3.frac (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((945173657609580976047518439037470382813386832267015961015622202014983692102570732279946205167200049177395836387807628713058829282183819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) - ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat))) = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((945173657609580976047518439037470382813386832267015961015622202014983692102570732279946205167200049177395836387807628713058829282183819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (212295093179030943452100157002024152825135039432899253601738752869126005446742229395827419816595721919938992649077855152440978129796625905966703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14854382903150389997491447090215687909643063667767517347412040600614773357273447154057285556231253119765132358961209973776164722804423655899268548707806479985767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) + ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat))) = N3.frac (14854382903150389997491447090215687909643063667767517347412040600614773357273447154057285556231253119765132358961209973776164722804423655899268548707806479985767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6622610979 : Int) * 1099511627776 - (105961775663 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G010082P04AtanUp - q11EdgeS002G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14854382903150389997491447090215687909643063667767517347412040600614773357273447154057285556231253119765132358961209973776164722804423655899268548707806479985767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) + ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P04AtanUp - q11EdgeS002G010082P04AtanDown)) = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P04AtanSeries.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fae1ec10dbbb2284
  have hBridge52 : q11EdgeS002G010082P04AtanSeries.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aafb5d8b8dd2881
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) - ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat))) = q11EdgeS002G010082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanH0) + ((q11EdgeS002G010082P04AtanDown * q11EdgeS002G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P04AtanUp - q11EdgeS002G010082P04AtanDown)) = q11EdgeS002G010082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3692e2ca7f479648 : q11EdgeS002G010082P04AtanShifted.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11bfc85e9fc85442 : q11EdgeS002G010082P04AtanShifted.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanShifted_exact : atanS q11EdgeS002G010082P04AtanReduced = q11EdgeS002G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P04AtanReduced q11EdgeS002G010082P04AtanRatio q11EdgeS002G010082P04AtanIndex q11EdgeS002G010082P04AtanSeries q11EdgeS002G010082P04AtanShifted
    q11EdgeS002G010082P04AtanIndex_exact q11EdgeS002G010082P04AtanRatio_exact q11EdgeS002G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04AtanSeries.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fae1ec10dbbb2284
  have hBridge5 : q11EdgeS002G010082P04AtanSeries.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aafb5d8b8dd2881
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P04AtanSeries.lo) = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P04AtanSeries.hi) = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P04AtanShifted.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3692e2ca7f479648
  have hBridge17 : q11EdgeS002G010082P04AtanShifted.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11bfc85e9fc85442
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P04AtanSeries.lo) = q11EdgeS002G010082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P04AtanSeries.hi) = q11EdgeS002G010082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d40564ea7296fee2 : q11EdgeS002G010082P04AtanPositive.lo = N3.frac (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed3d9b3405b33d2a : q11EdgeS002G010082P04AtanPositive.hi = N3.frac (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P04AtanPositive_exact : atanP q11EdgeS002G010082P04AtanMagnitude = q11EdgeS002G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P04AtanMagnitude q11EdgeS002G010082P04AtanReduced q11EdgeS002G010082P04AtanShifted q11EdgeS002G010082P04AtanPositive
    q11EdgeS002G010082P04AtanReduced_exact q11EdgeS002G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04AtanMagnitude = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (13216390117468892771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11942704483468892770 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P04AtanShifted.lo = N3.frac (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3692e2ca7f479648
  have hBridge24 : q11EdgeS002G010082P04AtanShifted.hi = N3.frac (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11bfc85e9fc85442
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14854382903291009160940430960278271956859096844009962950748384226105224082519772024032421898589572308177627354802104377888528484132749109963742089519428320963687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P04AtanShifted.hi) = N3.frac (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14854382903148918792495716405777564855555039640388439161588770608787313307716064110839539632581540035745803350608304796557106613268217239920829058090278130733977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P04AtanShifted.lo) = N3.frac (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P04AtanPositive.lo = N3.frac (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d40564ea7296fee2
  have hBridge46 : q11EdgeS002G010082P04AtanPositive.hi = N3.frac (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed3d9b3405b33d2a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P04AtanShifted.hi) = q11EdgeS002G010082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P04AtanShifted.lo) = q11EdgeS002G010082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P04AtanValue_exact : atanI q11EdgeS002G010082P04AtanArgument = q11EdgeS002G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P04AtanArgument q11EdgeS002G010082P04AtanMagnitude q11EdgeS002G010082P04AtanPositive q11EdgeS002G010082P04AtanValue
    q11EdgeS002G010082P04AtanMagnitude_exact q11EdgeS002G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04AtanArgument = N3.frac (13216390117468892771) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (13216390117468892771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13216390117468892771 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P04AtanPositive.lo = N3.frac (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d40564ea7296fee2
  have hBridge10 : q11EdgeS002G010082P04AtanPositive.hi = N3.frac (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed3d9b3405b33d2a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1621473274530 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 792025858577184563158874176480062195835263078281111883821040562511815898538169732666862352172921025107382413447033954139506661826284497313166259350697293760112748749737951232 rfl
  have hInt13 : (4348949726473444578695162287884666606271233989315125947435169376060971030581359962021346931525497407656618290713751672465409786494565797934956557436810552897230175627337405557 : Int) * 1099511627776 < ((1621473274530 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2156971740076449647536008421391921880396709740999085185024456631005991038642801573827475674003486030069851400283484913832697164595903653288577411154571544639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P04AtanPositive.lo) = N3.frac (1621473274530) 1099511627776 := root129_rdn_cert (1621473274530 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1621473274532 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 822879279781536276482523052844196412793353060460375518343242320047348318504010631113066977427654726804481488425510472999206136312441151146053644610907399865878453218101428223 rfl
  have hInt17 : (4348949726476154737409795782853122214407076436736353921045844575570692762820494596601776280428169237158752151334780336718717179601619650172059417530933788233172510618047343499 : Int) * 1099511627776 ≤ (1621473274532 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2126118318872097934212359545027787663438619758819821550502254873470458618676960675381271048748752328372752325305008394972997690109746999455690025894361438534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G010082P04AtanPositive.hi) = N3.frac (1621473274532) 1099511627776 := root129_rup_cert (1621473274532 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P04AtanValue.lo = N3.frac (810736637265) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G010082P04AtanValue.hi = N3.frac (405368318633) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621473274530 : Int) * 549755813888 = (810736637265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P04AtanPositive.lo) = q11EdgeS002G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621473274532 : Int) * 274877906944 = (405368318633 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P04AtanPositive.hi) = q11EdgeS002G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P04 : EV := ⟨⟨((-321828346733 : Rat) / 549755813888), ((-643656691987 : Rat) / 1099511627776)⟩, ⟨((1103506205195 : Rat) / 2199023255552), ((68969137937 : Rat) / 137438953472)⟩, ⟨((810736637265 : Rat) / 549755813888), ((405368318633 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G010082P04AtU_exact : edge q11EdgeS002G010082P04U q11EdgeS002G010082Y = q11EdgeS002G010082P04 := by
  refine q11Edge082_exact q11EdgeS002G010082P04U q11EdgeS002G010082Y q11EdgeS002G010082P04LogArgument q11EdgeS002G010082P04AtanArgument q11EdgeS002G010082P04LogValue q11EdgeS002G010082P04AtanValue q11EdgeS002G010082P04
    q11EdgeS002G010082P04LogArgument_exact q11EdgeS002G010082P04AtanArgument_exact q11EdgeS002G010082P04LogValue_exact q11EdgeS002G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P04U = N3.frac (13216390117468892771) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (13216390117468892771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13216390117468892771 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P04LogValue.lo = N3.frac (1103506205195) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P04LogValue.hi = N3.frac (68969137937) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1103506205195 : Int) * (2199023255552 : Int) = (1103506205195 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) = N3.frac (1103506205195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (68969137937 : Int) * (137438953472 : Int) = (68969137937 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) = N3.frac (68969137937) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P04AtanValue.lo = N3.frac (810736637265) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G010082P04AtanValue.hi = N3.frac (405368318633) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1103506205195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095517050357 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1095517050357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13216390117468892771 : Int) * (-1095517050357 : Int) * (17677220193726084550796247040000 : Int) = (-14478780717856926147188640269247 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-14478780717856926147188640269247) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (810736637265 : Int) * (6905164138174251777654784 : Int) = (1613474387252968048453125 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.lo) = N3.frac (1613474387252968048453125) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-14478780717856926147188640269247 : Int) * 6905164138174251777654784 + (1613474387252968048453125 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-10348286286489327943148640269247 : Int) * 17677220193726084550796247040000 * 6905164138174251777654784 := rfl
  have hBridge57 : ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.lo)) = N3.frac (-10348286286489327943148640269247) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((68969137937 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68469815535 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-68469815535) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220965252421576056884953088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (13216390117468892771 : Int) * (-68469815535 : Int) * (220965252421576056884953088000 : Int) = (-180984758676338413826212999497 : Int) * 8038669054133645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-180984758676338413826212999497) (220965252421576056884953088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (405368318633 : Int) * (3452582069087125888827392 : Int) = (806737193627479091128125 : Int) * 1607733810826729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.hi) = N3.frac (806737193627479091128125) (3452582069087125888827392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220965252421576056884953088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220965252421576056884953088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-180984758676338413826212999497 : Int) * 3452582069087125888827392 + (806737193627479091128125 : Int) * 220965252421576056884953088000) * (220965252421576056884953088000 : Int) = (-129353578284179751994012999497 : Int) * 220965252421576056884953088000 * 3452582069087125888827392 := rfl
  have hBridge77 : ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.hi)) = N3.frac (-129353578284179751994012999497) (220965252421576056884953088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-643656693466 : Int) * 17677220193726084550796247040000 ≤ (-10348286286489327943148640269247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14196296856614838087657956835328 rfl
  have hInt80 : (-10348286286489327943148640269247 : Int) * 1099511627776 < ((-643656693466 : Int)+1) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3480923337111246463138290204671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.lo))) = N3.frac (-643656693466) 1099511627776 := root129_rdn_cert (-643656693466 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220965252421576056884953088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-643656691987 : Int)-1) * 220965252421576056884953088000 < (-129353578284179751994012999497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76326947996601631194719715327 rfl
  have hInt84 : (-129353578284179751994012999497 : Int) * 1099511627776 ≤ (-643656691987 : Int) * 220965252421576056884953088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144638304424974425690233372672 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.hi))) = N3.frac (-643656691987) 1099511627776 := root129_rup_cert (-643656691987 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P04.g.lo = N3.frac (-321828346733) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-643656693466 : Int) * 549755813888 = (-321828346733 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.lo))) = q11EdgeS002G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P04.g.hi = N3.frac (-643656691987) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-643656691987 : Int) * 1099511627776 = (-643656691987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P04AtanValue.hi))) = q11EdgeS002G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P04.l.lo = N3.frac (1103506205195) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103506205195 : Int) * 2199023255552 = (1103506205195 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.lo) = q11EdgeS002G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P04.l.hi = N3.frac (68969137937) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (68969137937 : Int) * 137438953472 = (68969137937 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P04LogValue.hi) = q11EdgeS002G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P04.a.lo = N3.frac (810736637265) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (810736637265 : Int) * 549755813888 = (810736637265 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G010082P04AtanValue.lo = q11EdgeS002G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P04.a.hi = N3.frac (405368318633) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (405368318633 : Int) * 274877906944 = (405368318633 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G010082P04AtanValue.hi = q11EdgeS002G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P04_exact : edge (q11EdgeS002G010082X - pinnedEdge 4) q11EdgeS002G010082Y = q11EdgeS002G010082P04 := by
  rw [q11EdgeS002G010082P04U_exact]
  exact q11EdgeS002G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
