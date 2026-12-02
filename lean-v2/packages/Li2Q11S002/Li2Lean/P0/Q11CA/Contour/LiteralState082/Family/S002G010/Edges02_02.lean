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
def q11EdgeS002G010082P02U : Rat := ((15226057381002304021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082P02LogArgument : Rat := ((233455098463832723428906063310512768441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082P02AtanArgument : Rat := ((15226057381002304021 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082P02U_exact : q11EdgeS002G010082X - pinnedEdge 2 = q11EdgeS002G010082P02U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (16 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (15226057381002304021 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 2) = N3.frac (15226057381002304021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P02U = N3.frac (15226057381002304021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15226057381002304021 : Int) * 8038669054133645000 = (15226057381002304021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 2) = q11EdgeS002G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P02LogArgument_exact : q11EdgeS002G010082P02U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P02LogArgument := by
  have hBridge1 : q11EdgeS002G010082P02U = N3.frac (15226057381002304021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15226057381002304021 : Int) * (15226057381002304021 : Int) * (64620200161885910767461520986025000000 : Int) = (231832823369574741472906063310512768441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082P02U * q11EdgeS002G010082P02U) = N3.frac (231832823369574741472906063310512768441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02U ^ 2) = (q11EdgeS002G010082P02U * q11EdgeS002G010082P02U) := pow_two q11EdgeS002G010082P02U
  have hBridge8 : (q11EdgeS002G010082P02U ^ 2) = N3.frac (231832823369574741472906063310512768441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231832823369574741472906063310512768441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P02U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P02LogArgument = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 = (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P02U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P02AtanArgument_exact : q11EdgeS002G010082P02U / q11EdgeS002G010082Y = q11EdgeS002G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P02U = N3.frac (15226057381002304021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15226057381002304021 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (15226057381002304021 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P02U / q11EdgeS002G010082Y) = N3.frac (15226057381002304021) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P02AtanArgument = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15226057381002304021 : Int) * 1273685634000000000 = (15226057381002304021 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P02U / q11EdgeS002G010082Y) = q11EdgeS002G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P02LogK : Int := 2
def q11EdgeS002G010082P02LogDown : Rat := ((124132331435 : Rat) / 137438953472)
def q11EdgeS002G010082P02LogUp : Rat := ((993058651481 : Rat) / 1099511627776)
def q11EdgeS002G010082P02LogY : Rat := ((-13306622037 : Rat) / 261571284907)
theorem q11EdgeS002G010082P02LogK_exact : logRed q11EdgeS002G010082P02LogArgument = q11EdgeS002G010082P02LogK := by
  have hBridge1 : q11EdgeS002G010082P02LogArgument = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6058537380330680040177464833424758839 : Int) * 233455098463832723428906063310512768441 + (21887837504813936897500731240374737147 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P02LogArgument.num = (233455098463832723428906063310512768441 : Int) ∧ q11EdgeS002G010082P02LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (-6058537380330680040177464833424758839) (21887837504813936897500731240374737147) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 233455098463832723428906063310512768441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (233455098463832723428906063310512768441 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 233455098463832723428906063310512768441 = 127 := N3.log2 hInt5 hInt6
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
  have hInt21 : (233455098463832723428906063310512768441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P02LogArgument / pow2z (2 : Int)) = N3.frac (233455098463832723428906063310512768441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (233455098463832723428906063310512768441 : Int) * 3 ≤ (4 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333557907198676401992666145844861694677 rfl
  have hBridge42 : (q11EdgeS002G010082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (258480800647543643069846083944100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258480800647543643069846083944099999999 rfl
  have hInt45 : (2 : Int) * 258480800647543643069846083944100000000 ≤ (233455098463832723428906063310512768441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183403694096410884147026022043338305323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 233455098463832723428906063310512768441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G010082P02LogDown_exact : rdn (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK) = q11EdgeS002G010082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogArgument = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233455098463832723428906063310512768441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK) = N3.frac (233455098463832723428906063310512768441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993058651480 : Int) * 258480800647543643069846083944100000000 ≤ (233455098463832723428906063310512768441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54673839703918308851179659528071817216 rfl
  have hInt18 : (233455098463832723428906063310512768441 : Int) * 1099511627776 < ((993058651480 : Int)+1) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203806960943625334218666424416028182783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK)) = N3.frac (993058651480) 1099511627776 := root129_rdn_cert (993058651480 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P02LogDown = N3.frac (124132331435) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993058651480 : Int) * 137438953472 = (124132331435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK)) = q11EdgeS002G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P02LogUp_exact : rup (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK) = q11EdgeS002G010082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogArgument = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258480800647543643069846083944100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (233455098463832723428906063310512768441 : Int) * 1 * (258480800647543643069846083944100000000 : Int) = (233455098463832723428906063310512768441 : Int) * 64620200161885910767461520986025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK) = N3.frac (233455098463832723428906063310512768441) (258480800647543643069846083944100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (258480800647543643069846083944100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993058651481 : Int)-1) * 258480800647543643069846083944100000000 < (233455098463832723428906063310512768441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54673839703918308851179659528071817215 rfl
  have hInt18 : (233455098463832723428906063310512768441 : Int) * 1099511627776 ≤ (993058651481 : Int) * 258480800647543643069846083944100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203806960943625334218666424416028182784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK)) = N3.frac (993058651481) 1099511627776 := root129_rup_cert (993058651481 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P02LogUp = N3.frac (993058651481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993058651481 : Int) * 1099511627776 = (993058651481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P02LogArgument / pow2z q11EdgeS002G010082P02LogK)) = q11EdgeS002G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P02LogY_exact : logCoordinate q11EdgeS002G010082P02LogDown = q11EdgeS002G010082P02LogY := by
  have hBridge1 : q11EdgeS002G010082P02LogDown = N3.frac (124132331435) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((124132331435 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-13306622037 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P02LogDown - (1 : Rat)) = N3.frac (-13306622037) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((124132331435 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (261571284907 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P02LogDown + (1 : Rat)) = N3.frac (261571284907) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13306622037 : Int) * 137438953472 * (261571284907 : Int) = (-13306622037 : Int) * 137438953472 * (261571284907 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P02LogDown - (1 : Rat)) / (q11EdgeS002G010082P02LogDown + (1 : Rat))) = N3.frac (-13306622037) (261571284907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P02LogDown = ((q11EdgeS002G010082P02LogDown - (1 : Rat)) / (q11EdgeS002G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P02LogDown = N3.frac (-13306622037) (261571284907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt23 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13306622037 : Int) * 261571284907 = (-13306622037 : Int) * 261571284907 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P02LogDown = q11EdgeS002G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P02LogH0 : Rat := ((577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868 : Rat) / 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865)
def q11EdgeS002G010082P02LogH1 : Rat := ((8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561 : Rat) / 25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155)
def q11EdgeS002G010082P02LogH2 : Rat := ((24707841299049271975773191380080068286029727866036645210127379572476768 : Rat) / 123310802478605401500563662467854427457322414244678197305960752379077865)
def q11EdgeS002G010082P02LogH3 : Rat := ((51597431806731745781812594744878826395601492231 : Rat) / 360454945259823423281490882868639280527976540477)
def q11EdgeS002G010082P02LogH4 : Rat := ((754208503677208792249460 : Rat) / 6773534171701997633866251)
def q11EdgeS002G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P02LogP1 : Rat := ((177066190035574029369 : Rat) / 68419537087898965998649)
def q11EdgeS002G010082P02LogP2 : Rat := ((31352435653714015687899379785546474538161 : Rat) / 4681233055322382120538842634657652993869825201)
def q11EdgeS002G010082P02LogP3 : Rat := ((5551456329538632574191477389997990588812093083524950125250409 : Rat) / 320287798645728315585879642773647863525512764271891421573924032153449)
def q11EdgeS002G010082P02LogP4 : Rat := ((982975221420277798229705489332475989318101932282501690793791063371628278245261921 : Rat) / 21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401)
def q11EdgeS002G010082P02LogP5 : Rat := ((174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849 : Rat) / 1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249)
def q11EdgeS002G010082P02LogP6 : Rat := ((30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281 : Rat) / 102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601)
theorem q11EdgeS002G010082P02LogH6_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 6 0 = q11EdgeS002G010082P02LogH6 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P02LogH5_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 5 1 = q11EdgeS002G010082P02LogH5 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68419537087898965998649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH6)) = q11EdgeS002G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 5 0 q11EdgeS002G010082P02LogH6 q11EdgeS002G010082P02LogH5 q11EdgeS002G010082P02LogH6_exact hBridge32
theorem q11EdgeS002G010082P02LogH4_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 4 2 = q11EdgeS002G010082P02LogH4 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH4 = N3.frac (754208503677208792249460) (6773534171701997633866251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (752614907966888625985139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (1 : Int) * (752614907966888625985139 : Int) = (177066190035574029369 : Int) * 68419537087898965998649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH5) = N3.frac (177066190035574029369) (752614907966888625985139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (752614907966888625985139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6773534171701997633866251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 752614907966888625985139 + (177066190035574029369 : Int) * 9) * (6773534171701997633866251 : Int) = (754208503677208792249460 : Int) * 9 * 752614907966888625985139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH5)) = N3.frac (754208503677208792249460) (6773534171701997633866251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6773534171701997633866251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6773534171701997633866251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (754208503677208792249460 : Int) * 6773534171701997633866251 = (754208503677208792249460 : Int) * 6773534171701997633866251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH5)) = q11EdgeS002G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 4 1 q11EdgeS002G010082P02LogH5 q11EdgeS002G010082P02LogH4 q11EdgeS002G010082P02LogH5_exact hBridge32
theorem q11EdgeS002G010082P02LogH3_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 3 3 = q11EdgeS002G010082P02LogH3 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH3 = N3.frac (51597431806731745781812594744878826395601492231) (360454945259823423281490882868639280527976540477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH4 = N3.frac (754208503677208792249460) (6773534171701997633866251) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6773534171701997633866251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51493563608546203325927268981234182932568077211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (754208503677208792249460 : Int) * (51493563608546203325927268981234182932568077211 : Int) = (14838314026506065126475109092091923290487860 : Int) * 68419537087898965998649 * 6773534171701997633866251 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH4) = N3.frac (14838314026506065126475109092091923290487860) (51493563608546203325927268981234182932568077211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51493563608546203325927268981234182932568077211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (360454945259823423281490882868639280527976540477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51493563608546203325927268981234182932568077211 + (14838314026506065126475109092091923290487860 : Int) * 7) * (360454945259823423281490882868639280527976540477 : Int) = (51597431806731745781812594744878826395601492231 : Int) * 7 * 51493563608546203325927268981234182932568077211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH4)) = N3.frac (51597431806731745781812594744878826395601492231) (360454945259823423281490882868639280527976540477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (360454945259823423281490882868639280527976540477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360454945259823423281490882868639280527976540477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51597431806731745781812594744878826395601492231 : Int) * 360454945259823423281490882868639280527976540477 = (51597431806731745781812594744878826395601492231 : Int) * 360454945259823423281490882868639280527976540477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH4)) = q11EdgeS002G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 3 2 q11EdgeS002G010082P02LogH4 q11EdgeS002G010082P02LogH3 q11EdgeS002G010082P02LogH4_exact hBridge32
theorem q11EdgeS002G010082P02LogH2_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 2 4 = q11EdgeS002G010082P02LogH2 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH2 = N3.frac (24707841299049271975773191380080068286029727866036645210127379572476768) (123310802478605401500563662467854427457322414244678197305960752379077865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH3 = N3.frac (51597431806731745781812594744878826395601492231) (360454945259823423281490882868639280527976540477) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (360454945259823423281490882868639280527976540477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24662160495721080300112732493570885491464482848935639461192150475815573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (51597431806731745781812594744878826395601492231 : Int) * (24662160495721080300112732493570885491464482848935639461192150475815573 : Int) = (9136160665638335132091777301836558913049003420201149787045819332239 : Int) * 68419537087898965998649 * 360454945259823423281490882868639280527976540477 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH3) = N3.frac (9136160665638335132091777301836558913049003420201149787045819332239) (24662160495721080300112732493570885491464482848935639461192150475815573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24662160495721080300112732493570885491464482848935639461192150475815573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123310802478605401500563662467854427457322414244678197305960752379077865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24662160495721080300112732493570885491464482848935639461192150475815573 + (9136160665638335132091777301836558913049003420201149787045819332239 : Int) * 5) * (123310802478605401500563662467854427457322414244678197305960752379077865 : Int) = (24707841299049271975773191380080068286029727866036645210127379572476768 : Int) * 5 * 24662160495721080300112732493570885491464482848935639461192150475815573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH3)) = N3.frac (24707841299049271975773191380080068286029727866036645210127379572476768) (123310802478605401500563662467854427457322414244678197305960752379077865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123310802478605401500563662467854427457322414244678197305960752379077865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123310802478605401500563662467854427457322414244678197305960752379077865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24707841299049271975773191380080068286029727866036645210127379572476768 : Int) * 123310802478605401500563662467854427457322414244678197305960752379077865 = (24707841299049271975773191380080068286029727866036645210127379572476768 : Int) * 123310802478605401500563662467854427457322414244678197305960752379077865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH3)) = q11EdgeS002G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 2 3 q11EdgeS002G010082P02LogH3 q11EdgeS002G010082P02LogH2 q11EdgeS002G010082P02LogH3_exact hBridge32
theorem q11EdgeS002G010082P02LogH1_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 1 5 = q11EdgeS002G010082P02LogH1 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH1 = N3.frac (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561) (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH2 = N3.frac (24707841299049271975773191380080068286029727866036645210127379572476768) (123310802478605401500563662467854427457322414244678197305960752379077865) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123310802478605401500563662467854427457322414244678197305960752379077865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (24707841299049271975773191380080068286029727866036645210127379572476768 : Int) * (8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385 : Int) = (4374923322826262683040901214855843752984940130754686199252469829917594750416219208902199392 : Int) * 68419537087898965998649 * 123310802478605401500563662467854427457322414244678197305960752379077865 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH2) = N3.frac (4374923322826262683040901214855843752984940130754686199252469829917594750416219208902199392) (8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385 + (4374923322826262683040901214855843752984940130754686199252469829917594750416219208902199392 : Int) * 3) * (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 : Int) = (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561 : Int) * 3 * 8436868023523526010700730044840675760700237746369664982904523982241531536391136390523455804385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH2)) = N3.frac (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561) (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561 : Int) * 25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 = (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561 : Int) * 25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH2)) = q11EdgeS002G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 1 4 q11EdgeS002G010082P02LogH2 q11EdgeS002G010082P02LogH1 q11EdgeS002G010082P02LogH2_exact hBridge32
theorem q11EdgeS002G010082P02LogH0_exact : hsum (q11EdgeS002G010082P02LogY ^ 2) 0 6 = q11EdgeS002G010082P02LogH0 := by
  have hBridge1 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt2 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge6 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge8 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P02LogH0 = N3.frac (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868) (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P02LogH1 = N3.frac (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561) (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155) := rfl
  have hInt19 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (177066190035574029369 : Int) * (8449992793492004798749852748485243291959192566761929041502281391731284320642385048150162402561 : Int) * (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) = (498736009923895458993292040004242165696437092801373990116225399765084065524278791722512407717274289673608204938003 : Int) * 68419537087898965998649 * 25310604070570578032102190134522027282100713239108994948713571946724594609173409171570367413155 := rfl
  have hBridge23 : ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH1) = N3.frac (498736009923895458993292040004242165696437092801373990116225399765084065524278791722512407717274289673608204938003) (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 + (498736009923895458993292040004242165696437092801373990116225399765084065524278791722512407717274289673608204938003 : Int) * 1) * (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) = (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868 : Int) * 1 * 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH1)) = N3.frac (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868) (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868 : Int) * 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 = (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868 : Int) * 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P02LogY ^ 2) * q11EdgeS002G010082P02LogH1)) = q11EdgeS002G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 0 5 q11EdgeS002G010082P02LogH1 q11EdgeS002G010082P02LogH0 q11EdgeS002G010082P02LogH1_exact hBridge32
theorem q11EdgeS002G010082P02LogP0_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P02LogP0 := by
  have hBridge1 : q11EdgeS002G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P02LogP1_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P02LogP1 := by
  have hBridge1 : q11EdgeS002G010082P02LogP1 = N3.frac (177066190035574029369) (68419537087898965998649) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (177066190035574029369 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 1 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP0 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177066190035574029369 : Int) * 68419537087898965998649 = (177066190035574029369 : Int) * 68419537087898965998649 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP0 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 0 q11EdgeS002G010082P02LogP0 q11EdgeS002G010082P02LogP1 q11EdgeS002G010082P02LogP0_exact hBridge19
theorem q11EdgeS002G010082P02LogP2_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P02LogP2 := by
  have hBridge1 : q11EdgeS002G010082P02LogP2 = N3.frac (31352435653714015687899379785546474538161) (4681233055322382120538842634657652993869825201) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP1 = N3.frac (177066190035574029369) (68419537087898965998649) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4681233055322382120538842634657652993869825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177066190035574029369 : Int) * (177066190035574029369 : Int) * (4681233055322382120538842634657652993869825201 : Int) = (31352435653714015687899379785546474538161 : Int) * 68419537087898965998649 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP1 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (31352435653714015687899379785546474538161) (4681233055322382120538842634657652993869825201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4681233055322382120538842634657652993869825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4681233055322382120538842634657652993869825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31352435653714015687899379785546474538161 : Int) * 4681233055322382120538842634657652993869825201 = (31352435653714015687899379785546474538161 : Int) * 4681233055322382120538842634657652993869825201 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP1 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 1 q11EdgeS002G010082P02LogP1 q11EdgeS002G010082P02LogP2 q11EdgeS002G010082P02LogP1_exact hBridge19
theorem q11EdgeS002G010082P02LogP3_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P02LogP3 := by
  have hBridge1 : q11EdgeS002G010082P02LogP3 = N3.frac (5551456329538632574191477389997990588812093083524950125250409) (320287798645728315585879642773647863525512764271891421573924032153449) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP2 = N3.frac (31352435653714015687899379785546474538161) (4681233055322382120538842634657652993869825201) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (4681233055322382120538842634657652993869825201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (320287798645728315585879642773647863525512764271891421573924032153449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31352435653714015687899379785546474538161 : Int) * (177066190035574029369 : Int) * (320287798645728315585879642773647863525512764271891421573924032153449 : Int) = (5551456329538632574191477389997990588812093083524950125250409 : Int) * 4681233055322382120538842634657652993869825201 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP2 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (5551456329538632574191477389997990588812093083524950125250409) (320287798645728315585879642773647863525512764271891421573924032153449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (320287798645728315585879642773647863525512764271891421573924032153449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320287798645728315585879642773647863525512764271891421573924032153449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5551456329538632574191477389997990588812093083524950125250409 : Int) * 320287798645728315585879642773647863525512764271891421573924032153449 = (5551456329538632574191477389997990588812093083524950125250409 : Int) * 320287798645728315585879642773647863525512764271891421573924032153449 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP2 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 2 q11EdgeS002G010082P02LogP2 q11EdgeS002G010082P02LogP3 q11EdgeS002G010082P02LogP2_exact hBridge19
theorem q11EdgeS002G010082P02LogP4_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P02LogP4 := by
  have hBridge1 : q11EdgeS002G010082P02LogP4 = N3.frac (982975221420277798229705489332475989318101932282501690793791063371628278245261921) (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP3 = N3.frac (5551456329538632574191477389997990588812093083524950125250409) (320287798645728315585879642773647863525512764271891421573924032153449) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (320287798645728315585879642773647863525512764271891421573924032153449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5551456329538632574191477389997990588812093083524950125250409 : Int) * (177066190035574029369 : Int) * (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 : Int) = (982975221420277798229705489332475989318101932282501690793791063371628278245261921 : Int) * 320287798645728315585879642773647863525512764271891421573924032153449 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP3 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (982975221420277798229705489332475989318101932282501690793791063371628278245261921) (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (982975221420277798229705489332475989318101932282501690793791063371628278245261921 : Int) * 21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 = (982975221420277798229705489332475989318101932282501690793791063371628278245261921 : Int) * 21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP3 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 3 q11EdgeS002G010082P02LogP3 q11EdgeS002G010082P02LogP4 q11EdgeS002G010082P02LogP3_exact hBridge19
theorem q11EdgeS002G010082P02LogP5_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P02LogP5 := by
  have hBridge1 : q11EdgeS002G010082P02LogP5 = N3.frac (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849) (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP4 = N3.frac (982975221420277798229705489332475989318101932282501690793791063371628278245261921) (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982975221420277798229705489332475989318101932282501690793791063371628278245261921 : Int) * (177066190035574029369 : Int) * (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 : Int) = (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849 : Int) * 21913942918242924703118779337248508469351266873687441514037724629198783211405549066294690401 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP4 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849) (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849 : Int) * 1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 = (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849 : Int) * 1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP4 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 4 q11EdgeS002G010082P02LogP4 q11EdgeS002G010082P02LogP5 q11EdgeS002G010082P02LogP4_exact hBridge19
theorem q11EdgeS002G010082P02LogP6_exact : (q11EdgeS002G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P02LogP6 := by
  have hBridge1 : q11EdgeS002G010082P02LogP6 = N3.frac (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281) (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601) := rfl
  have hBridge2 : q11EdgeS002G010082P02LogP5 = N3.frac (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849) (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249) := rfl
  have hBridge3 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hInt4 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge8 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge10 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge9.trans hBridge8
  have hInt11 : (1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174051677356263367869926936104549365980771024230390066479768023600353253536380458435198841362751357849 : Int) * (177066190035574029369 : Int) * (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 : Int) = (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281 : Int) * 1499341830236822685180219219597161291065988078474728545150125274386316174701582273113324636265724177749461239268249 * 68419537087898965998649 := rfl
  have hBridge15 : (q11EdgeS002G010082P02LogP5 * (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281) (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281 : Int) * 102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 = (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281 : Int) * 102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 := rfl
  have hBridge19 : (q11EdgeS002G010082P02LogP5 * (q11EdgeS002G010082P02LogY ^ 2)) = q11EdgeS002G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02LogY ^ 2) 5 q11EdgeS002G010082P02LogP5 q11EdgeS002G010082P02LogP6 q11EdgeS002G010082P02LogP5_exact hBridge19
def q11EdgeS002G010082P02LogPositive : QI := ⟨((1412281677287 : Rat) / 1099511627776), ((1412281677289 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P02LogPositive_exact : logPos q11EdgeS002G010082P02LogArgument q11EdgeS002G010082P02LogK = q11EdgeS002G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P02LogArgument q11EdgeS002G010082P02LogK q11EdgeS002G010082P02LogDown q11EdgeS002G010082P02LogUp q11EdgeS002G010082P02LogY q11EdgeS002G010082P02LogH0 q11EdgeS002G010082P02LogP6 q11EdgeS002G010082P02LogPositive
    q11EdgeS002G010082P02LogDown_exact q11EdgeS002G010082P02LogUp_exact q11EdgeS002G010082P02LogY_exact q11EdgeS002G010082P02LogH0_exact q11EdgeS002G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02LogDown = N3.frac (124132331435) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G010082P02LogUp = N3.frac (993058651481) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P02LogY = N3.frac (-13306622037) (261571284907) := rfl
  have hBridge7 : q11EdgeS002G010082P02LogH0 = N3.frac (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868) (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865) := rfl
  have hBridge8 : q11EdgeS002G010082P02LogP6 = N3.frac (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281) (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (124132331435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124132331434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (261571284907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261571284906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13306622037 : Int) * 1 < (0 : Int) * 261571284907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13306622036 rfl
  have hBridge16 : q11EdgeS002G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082P02LogY) = N3.frac (13306622037) (261571284907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13306622037) (261571284907))
  have hInt18 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13306622037 : Int) * (577745340651100629253377691584911339226101847305571863872914456038496811325633453940352497370021082723216185323213868 : Int) * (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) = (-7687838881682007561527562447527970683237229366962731636698487668137729389939905301187119025051907082519348463136953623592809116 : Int) * 261571284907 * 577246604641176733794384399544907097060405410212770489882798230638731727260109175148629984962303808433542577118275865 := rfl
  have hBridge22 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0) = N3.frac (-7687838881682007561527562447527970683237229366962731636698487668137729389939905301187119025051907082519348463136953623592809116) (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7687838881682007561527562447527970683237229366962731636698487668137729389939905301187119025051907082519348463136953623592809116 : Int) * (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) = (-15375677763364015123055124895055941366474458733925463273396975336275458779879810602374238050103814165038696926273907247185618232 : Int) * 1 * 150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) = N3.frac (-15375677763364015123055124895055941366474458733925463273396975336275458779879810602374238050103814165038696926273907247185618232) (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26833100351315902903318367359409776426227897780845848315743750638850616348714842460650431296378345237556897432817604065375470292786491726034635894107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13306622037 : Int) * (30818667378774546667291803479109629697998164122783129190655342870021763373656965925651922270848238217642314096764954667281 : Int) * (26833100351315902903318367359409776426227897780845848315743750638850616348714842460650431296378345237556897432817604065375470292786491726034635894107 : Int) = (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 261571284907 * 102584273961326605027465998903373947657296078631010218221880513120870679933219029353469747362563255910430994871962672005331161596282595601 := rfl
  have hBridge32 : ((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) = N3.frac (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397) (26833100351315902903318367359409776426227897780845848315743750638850616348714842460650431296378345237556897432817604065375470292786491726034635894107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (261571284907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13306622037 : Int) * (-13306622037 : Int) * (68419537087898965998649 : Int) = (177066190035574029369 : Int) * 261571284907 * 261571284907 := rfl
  have hBridge37 : (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) = N3.frac (177066190035574029369) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082P02LogY ^ 2) = (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogY) := pow_two q11EdgeS002G010082P02LogY
  have hBridge39 : (q11EdgeS002G010082P02LogY ^ 2) = N3.frac (177066190035574029369) (68419537087898965998649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 68419537087898965998649 - (177066190035574029369 : Int) * 1) * (68419537087898965998649 : Int) = (68242470897863391969280 : Int) * 1 * 68419537087898965998649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2)) = N3.frac (68242470897863391969280) (68419537087898965998649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26833100351315902903318367359409776426227897780845848315743750638850616348714842460650431296378345237556897432817604065375470292786491726034635894107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68419537087898965998649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26763657688470262897699285184849264618566357306076965413350733156701257014602362914394530225446647097107605530846980454750570343432979403290747863040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68242470897863391969280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 68419537087898965998649 * (26763657688470262897699285184849264618566357306076965413350733156701257014602362914394530225446647097107605530846980454750570343432979403290747863040 : Int) = (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 26833100351315902903318367359409776426227897780845848315743750638850616348714842460650431296378345237556897432817604065375470292786491726034635894107 * (68242470897863391969280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))) = N3.frac (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397) (26763657688470262897699285184849264618566357306076965413350733156701257014602362914394530225446647097107605530846980454750570343432979403290747863040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26763657688470262897699285184849264618566357306076965413350733156701257014602362914394530225446647097107605530846980454750570343432979403290747863040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * (13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 : Int) = (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 1 * 26763657688470262897699285184849264618566357306076965413350733156701257014602362914394530225446647097107605530846980454750570343432979403290747863040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2)))) = N3.frac (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397) (13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G010082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((993058651481 : Int) * 137438953472 - (124132331435 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993058651480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (124132331435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (993058651480 : Int) = (1 : Int) * 1099511627776 * (124132331435 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) / q11EdgeS002G010082P02LogDown) = N3.frac (1) (993058651480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15375677763364015123055124895055941366474458733925463273396975336275458779879810602374238050103814165038696926273907247185618232 : Int) * 13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 - (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555) * (4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192 : Int) = (-428275200939303839725060749849156021105153148299130858524082074022818376359253343022105192502839956059268195679279342266054381936746249459790206077 : Int) * 150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 * 13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) = N3.frac (-428275200939303839725060749849156021105153148299130858524082074022818376359253343022105192502839956059268195679279342266054381936746249459790206077) (4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-428275200939303839725060749849156021105153148299130858524082074022818376359253343022105192502839956059268195679279342266054381936746249459790206077 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192) * (2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000 : Int) = (2575916024858007290779158970646520676937576686392308145996788127537413932701154409013270627567352133957931828063425867128690304559273701379038852528031332032556639 : Int) * 4205717636759612741067030529047741582917570433812094564955115210338768959437514172261997606855901686688338011990239785746518196825182477659974664192 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogK : Rat) * L2.lo)) = N3.frac (2575916024858007290779158970646520676937576686392308145996788127537413932701154409013270627567352133957931828063425867128690304559273701379038852528031332032556639) (2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15375677763364015123055124895055941366474458733925463273396975336275458779879810602374238050103814165038696926273907247185618232 : Int) * 13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 + (410092358493374408737670019284593467678292025501768760660192359906022423177503248064837972480680249349504818943688296184947357471397 : Int) * 150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555) * (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) = (-14989632032875625368345239390483468509939935929413291125918311551885908648341949073280371832527941035638992273809291290205886606643602662250792841961 : Int) * 150991136084195627939070616930037015426033605743688797298935377024799193220294235548727057867297895130861314814719555320536869555 * 13381828844235131448849642592424632309283178653038482706675366578350628507301181457197265112723323548553802765423490227375285171716489701645373931520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) = N3.frac (-14989632032875625368345239390483468509939935929413291125918311551885908648341949073280371832527941035638992273809291290205886606643602662250792841961) (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993058651480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14989632032875625368345239390483468509939935929413291125918311551885908648341949073280371832527941035638992273809291290205886606643602662250792841961 : Int) * 993058651480 + (1 : Int) * 147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720) * (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) = (-14989632032727396341724095224891584583003009551967745561651774147817222801498762258229320709058431703531485081243191407362279569040546970387720139497 : Int) * 147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 * 993058651480 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) / q11EdgeS002G010082P02LogDown)) = N3.frac (-14989632032727396341724095224891584583003009551967745561651774147817222801498762258229320709058431703531485081243191407362279569040546970387720139497) (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14989632032727396341724095224891584583003009551967745561651774147817222801498762258229320709058431703531485081243191407362279569040546970387720139497 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720) * (14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000 : Int) = (18031412174020188117453646567414023744715384634139083848215703573874975359282032089543630901884656995372419769101327670435062121880820960475262300011260177102289767 : Int) * 147200117286586445937346068516670955402114965183423309773429032361856913580312996029169916239956559034091830419658392501128136888881386718099113246720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) / q11EdgeS002G010082P02LogDown)) + ((q11EdgeS002G010082P02LogK : Rat) * L2.hi)) = N3.frac (18031412174020188117453646567414023744715384634139083848215703573874975359282032089543630901884656995372419769101327670435062121880820960475262300011260177102289767) (14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412281677287 : Int) * 2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000 ≤ (2575916024858007290779158970646520676937576686392308145996788127537413932701154409013270627567352133957931828063425867128690304559273701379038852528031332032556639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944287734732718713926360674859509895558385685546641983332875929412464198847272112779126638192110788235395768403619702960637253901380122897790551845880773805604864 rfl
  have hInt115 : (2575916024858007290779158970646520676937576686392308145996788127537413932701154409013270627567352133957931828063425867128690304559273701379038852528031332032556639 : Int) * 1099511627776 < ((1412281677287 : Int)+1) * 2005442446117216463597789062999602118929658142953917772748525242967018584936863981371878436496687739700478559489364521859416101849166144208896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061154711384497749671428388140092223371272457407275789415649313554554386089591868592751798304576951465082791085744818898778847947786021311105448154119226194395135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogK : Rat) * L2.lo))) = N3.frac (1412281677287) 1099511627776 := root129_rdn_cert (1412281677287 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412281677289 : Int)-1) * 14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000 < (18031412174020188117453646567414023744715384634139083848215703573874975359282032089543630901884656995372419769101327670435062121880820960475262300011260177102289767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8115803061618683253888299491612434976358405416155213915293695600959647081053742909066069417312712537110145500811033741876957234712094950668004454784664570997768191 rfl
  have hInt119 : (18031412174020188117453646567414023744715384634139083848215703573874975359282032089543630901884656995372419769101327670435062121880820960475262300011260177102289767 : Int) * 1099511627776 ≤ (1412281677289 : Int) * 14038097122820515245184523440997214832507607000677424409239676700769130094558047869603149055476814177903349916425551653015912712944163009462272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5922294061201831991296223949384779856149201584522210493945981099809483013504304960537079638164101640793204415614517911138955478232068058794267545215335429002231808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) / q11EdgeS002G010082P02LogDown)) + ((q11EdgeS002G010082P02LogK : Rat) * L2.hi))) = N3.frac (1412281677289) 1099511627776 := root129_rup_cert (1412281677289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082P02LogPositive.lo = N3.frac (1412281677287) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G010082P02LogPositive.hi = N3.frac (1412281677289) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412281677287 : Int) * 1099511627776 = (1412281677287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogK : Rat) * L2.lo))) = q11EdgeS002G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412281677289 : Int) * 1099511627776 = (1412281677289 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082P02LogY * q11EdgeS002G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082P02LogY) * q11EdgeS002G010082P02LogP6) / ((1 : Rat) - (q11EdgeS002G010082P02LogY ^ 2))))) + ((q11EdgeS002G010082P02LogUp - q11EdgeS002G010082P02LogDown) / q11EdgeS002G010082P02LogDown)) + ((q11EdgeS002G010082P02LogK : Rat) * L2.hi))) = q11EdgeS002G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082P02LogValue : QI := ⟨((1412281677287 : Rat) / 1099511627776), ((1412281677289 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P02LogValue_exact : logI q11EdgeS002G010082P02LogArgument = q11EdgeS002G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P02LogArgument q11EdgeS002G010082P02LogK q11EdgeS002G010082P02LogPositive q11EdgeS002G010082P02LogValue q11EdgeS002G010082P02LogK_exact q11EdgeS002G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02LogArgument = N3.frac (233455098463832723428906063310512768441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (233455098463832723428906063310512768441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233455098463832723428906063310512768440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P02LogPositive.lo = N3.frac (1412281677287) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P02LogPositive.hi = N3.frac (1412281677289) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082P02LogValue.lo = N3.frac (1412281677287) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P02LogValue.hi = N3.frac (1412281677289) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412281677287 : Int) * 1099511627776 = (1412281677287 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P02LogPositive.lo = q11EdgeS002G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1412281677289 : Int) * 1099511627776 = (1412281677289 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082P02LogPositive.hi = q11EdgeS002G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P02AtanMagnitude : Rat := ((15226057381002304021 : Rat) / 1273685634000000000)
def q11EdgeS002G010082P02AtanReduced : Rat := ((1273685634000000000 : Rat) / 15226057381002304021)
def q11EdgeS002G010082P02AtanRatio : Rat := ((1273685634000000000 : Rat) / 15226057381002304021)
def q11EdgeS002G010082P02AtanDown : Rat := ((22994005107 : Rat) / 274877906944)
def q11EdgeS002G010082P02AtanUp : Rat := ((91976020429 : Rat) / 1099511627776)
def q11EdgeS002G010082P02AtanIndex : Nat := 0
theorem q11EdgeS002G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P02AtanArgument = q11EdgeS002G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P02AtanArgument = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (15226057381002304021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15226057381002304021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P02AtanMagnitude = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15226057381002304021 : Int) * 1273685634000000000 = (15226057381002304021 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P02AtanArgument = q11EdgeS002G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P02AtanMagnitude = q11EdgeS002G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P02AtanMagnitude = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (15226057381002304021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13952371747002304020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (15226057381002304021 : Int) = (1273685634000000000 : Int) * 1 * (15226057381002304021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P02AtanMagnitude) = N3.frac (1273685634000000000) (15226057381002304021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P02AtanReduced = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hInt14 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 15226057381002304021 = (1273685634000000000 : Int) * 15226057381002304021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P02AtanMagnitude) = q11EdgeS002G010082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P02AtanIndex_exact : atIdx q11EdgeS002G010082P02AtanReduced = q11EdgeS002G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P02AtanReduced = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (15226057381002304021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15226057381002304020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1273685634000000000 : Int) * 8 < (1 : Int) * 15226057381002304021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5036572309002304020 rfl
  have hBridge13 : q11EdgeS002G010082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P02AtanIndex]
theorem q11EdgeS002G010082P02AtanRatio_exact : (q11EdgeS002G010082P02AtanReduced - (q11EdgeS002G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P02AtanReduced * ((q11EdgeS002G010082P02AtanIndex : Rat) / 4)) = q11EdgeS002G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P02AtanReduced = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 1 - (0 : Int) * 15226057381002304021) * (15226057381002304021 : Int) = (1273685634000000000 : Int) * 15226057381002304021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P02AtanReduced - ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273685634000000000) (15226057381002304021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15226057381002304021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P02AtanReduced * ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P02AtanReduced * ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1273685634000000000 : Int) * 1 * (15226057381002304021 : Int) = (1273685634000000000 : Int) * 15226057381002304021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P02AtanReduced - ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P02AtanReduced * ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1273685634000000000) (15226057381002304021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P02AtanRatio = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hInt35 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15226057381002304021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1273685634000000000 : Int) * 15226057381002304021 = (1273685634000000000 : Int) * 15226057381002304021 := rfl
  have hBridge38 : ((q11EdgeS002G010082P02AtanReduced - ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P02AtanReduced * ((q11EdgeS002G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P02AtanDown_exact : rdn q11EdgeS002G010082P02AtanRatio = q11EdgeS002G010082P02AtanDown := by
  have hBridge1 : q11EdgeS002G010082P02AtanRatio = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hInt2 : 0 < (15226057381002304021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91976020428 : Int) * 15226057381002304021 ≤ (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278476233437459012 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 < ((91976020428 : Int)+1) * 15226057381002304021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13947581147564845008 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P02AtanRatio) = N3.frac (91976020428) 1099511627776 := root129_rdn_cert (91976020428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91976020428 : Int) * 274877906944 = (22994005107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P02AtanRatio) = q11EdgeS002G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P02AtanUp_exact : rup q11EdgeS002G010082P02AtanRatio = q11EdgeS002G010082P02AtanUp := by
  have hBridge1 : q11EdgeS002G010082P02AtanRatio = N3.frac (1273685634000000000) (15226057381002304021) := rfl
  have hInt2 : 0 < (15226057381002304021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91976020429 : Int)-1) * 15226057381002304021 < (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278476233437459011 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 ≤ (91976020429 : Int) * 15226057381002304021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13947581147564845009 rfl
  have hBridge5 : (rup q11EdgeS002G010082P02AtanRatio) = N3.frac (91976020429) 1099511627776 := root129_rup_cert (91976020429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P02AtanUp = N3.frac (91976020429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91976020429 : Int) * 1099511627776 = (91976020429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P02AtanRatio) = q11EdgeS002G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P02AtanH0 : Rat := ((945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G010082P02AtanH1 : Rat := ((12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G010082P02AtanH2 : Rat := ((33049536170451211387747012511353561023305258615695364468361137134817717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G010082P02AtanH3 : Rat := ((62459067070846247441274297097183498776718759671 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G010082P02AtanH4 : Rat := ((826377982547310878877455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P02AtanP1 : Rat := ((528724270860742081449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G010082P02AtanP2 : Rat := ((279549354597223358085683065237156949939601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G010082P02AtanP3 : Rat := ((147804528679007957374539986393510490891403010722378459572561849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G010082P02AtanP4 : Rat := ((78147841655724124249802494514714184201129064835875706570312576018784414757548039201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G010082P02AtanP5 : Rat := ((41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G010082P02AtanP6 : Rat := ((21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G010082P02AtanH6_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 6 0 = q11EdgeS002G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P02AtanH5_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 5 1 = q11EdgeS002G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-528724270860742081449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH6)) = q11EdgeS002G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 5 0 q11EdgeS002G010082P02AtanH6 q11EdgeS002G010082P02AtanH5 q11EdgeS002G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4634c5fd50615876 : q11EdgeS002G010082P02AtanH4 = N3.frac (826377982547310878877455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanH4_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 4 2 = q11EdgeS002G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH4 = N3.frac (826377982547310878877455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4634c5fd50615876
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-528724270860742081449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-528724270860742081449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH5) = N3.frac (-528724270860742081449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-528724270860742081449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826377982547310878877455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH5)) = N3.frac (826377982547310878877455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826377982547310878877455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826377982547310878877455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH5)) = q11EdgeS002G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 4 1 q11EdgeS002G010082P02AtanH5 q11EdgeS002G010082P02AtanH4 q11EdgeS002G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e4d809edf348ed9 : q11EdgeS002G010082P02AtanH3 = N3.frac (62459067070846247441274297097183498776718759671) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanH3_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 3 3 = q11EdgeS002G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH3 = N3.frac (62459067070846247441274297097183498776718759671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e4d809edf348ed9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH4 = N3.frac (826377982547310878877455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4634c5fd50615876
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-528724270860742081449 : Int) * (826377982547310878877455 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-48547344030855332184326508370612460588870255 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH4) = N3.frac (-48547344030855332184326508370612460588870255) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-48547344030855332184326508370612460588870255 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62459067070846247441274297097183498776718759671 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH4)) = N3.frac (62459067070846247441274297097183498776718759671) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62459067070846247441274297097183498776718759671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62459067070846247441274297097183498776718759671 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH4)) = q11EdgeS002G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 3 2 q11EdgeS002G010082P02AtanH4 q11EdgeS002G010082P02AtanH3 q11EdgeS002G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d3d7870ed47ba1e : q11EdgeS002G010082P02AtanH2 = N3.frac (33049536170451211387747012511353561023305258615695364468361137134817717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanH2_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 2 4 = q11EdgeS002G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH2 = N3.frac (33049536170451211387747012511353561023305258615695364468361137134817717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d3d7870ed47ba1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH3 = N3.frac (62459067070846247441274297097183498776718759671) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0e4d809edf348ed9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-528724270860742081449 : Int) * (62459067070846247441274297097183498776718759671 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-33023624695675367856550015170924793323140662574924165671702138443279 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH3) = N3.frac (-33023624695675367856550015170924793323140662574924165671702138443279) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-33023624695675367856550015170924793323140662574924165671702138443279 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33049536170451211387747012511353561023305258615695364468361137134817717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH3)) = N3.frac (33049536170451211387747012511353561023305258615695364468361137134817717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33049536170451211387747012511353561023305258615695364468361137134817717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33049536170451211387747012511353561023305258615695364468361137134817717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH3)) = q11EdgeS002G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 2 3 q11EdgeS002G010082P02AtanH3 q11EdgeS002G010082P02AtanH2 q11EdgeS002G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d1cf949045d85aa : q11EdgeS002G010082P02AtanH1 = N3.frac (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanH1_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 1 5 = q11EdgeS002G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH1 = N3.frac (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d1cf949045d85aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH2 = N3.frac (33049536170451211387747012511353561023305258615695364468361137134817717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2d3d7870ed47ba1e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-528724270860742081449 : Int) * (33049536170451211387747012511353561023305258615695364468361137134817717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-17474091914007538865880414274139133627601434708302748819499048720974231487135119859782231933 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH2) = N3.frac (-17474091914007538865880414274139133627601434708302748819499048720974231487135119859782231933) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-17474091914007538865880414274139133627601434708302748819499048720974231487135119859782231933 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH2)) = N3.frac (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH2)) = q11EdgeS002G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 1 4 q11EdgeS002G010082P02AtanH2 q11EdgeS002G010082P02AtanH1 q11EdgeS002G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_db1effad113cd024 : q11EdgeS002G010082P02AtanH0 = N3.frac (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanH0_exact : hsum (-q11EdgeS002G010082P02AtanDown ^ 2) 0 6 = q11EdgeS002G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge8 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (-528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P02AtanH0 = N3.frac (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db1effad113cd024
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P02AtanH1 = N3.frac (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d1cf949045d85aa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-528724270860742081449 : Int) * (12495719338478411674815984197779352071194241000857259057460128021860066112080748750510381140361 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-2202263365372490865376996016945011972455751695592214634538702798974581994041158780697381999911949575102213787754363 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH1) = N3.frac (-2202263365372490865376996016945011972455751695592214634538702798974581994041158780697381999911949575102213787754363) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-2202263365372490865376996016945011972455751695592214634538702798974581994041158780697381999911949575102213787754363 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH1)) = N3.frac (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P02AtanDown ^ 2)) * q11EdgeS002G010082P02AtanH1)) = q11EdgeS002G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P02AtanDown ^ 2) 0 5 q11EdgeS002G010082P02AtanH1 q11EdgeS002G010082P02AtanH0 q11EdgeS002G010082P02AtanH1_exact hBridge33
theorem q11EdgeS002G010082P02AtanP0_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d13ad6cf80c32080 : q11EdgeS002G010082P02AtanP1 = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP1_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP1 = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d13ad6cf80c32080
  have hBridge2 : q11EdgeS002G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP0 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (528724270860742081449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (528724270860742081449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP0 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 0 q11EdgeS002G010082P02AtanP0 q11EdgeS002G010082P02AtanP1 q11EdgeS002G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99b361bdd4719ca8 : q11EdgeS002G010082P02AtanP2 = N3.frac (279549354597223358085683065237156949939601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP2_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP2 = N3.frac (279549354597223358085683065237156949939601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_99b361bdd4719ca8
  have hBridge2 : q11EdgeS002G010082P02AtanP1 = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d13ad6cf80c32080
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (528724270860742081449 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (279549354597223358085683065237156949939601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP1 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (279549354597223358085683065237156949939601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (279549354597223358085683065237156949939601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (279549354597223358085683065237156949939601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP1 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 1 q11EdgeS002G010082P02AtanP1 q11EdgeS002G010082P02AtanP2 q11EdgeS002G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c51755b0e8289d4 : q11EdgeS002G010082P02AtanP3 = N3.frac (147804528679007957374539986393510490891403010722378459572561849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP3_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP3 = N3.frac (147804528679007957374539986393510490891403010722378459572561849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1c51755b0e8289d4
  have hBridge2 : q11EdgeS002G010082P02AtanP2 = N3.frac (279549354597223358085683065237156949939601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_99b361bdd4719ca8
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (279549354597223358085683065237156949939601 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (147804528679007957374539986393510490891403010722378459572561849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP2 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (147804528679007957374539986393510490891403010722378459572561849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147804528679007957374539986393510490891403010722378459572561849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (147804528679007957374539986393510490891403010722378459572561849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP2 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 2 q11EdgeS002G010082P02AtanP2 q11EdgeS002G010082P02AtanP3 q11EdgeS002G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_afcb06b748994d1a : q11EdgeS002G010082P02AtanP4 = N3.frac (78147841655724124249802494514714184201129064835875706570312576018784414757548039201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP4_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP4 = N3.frac (78147841655724124249802494514714184201129064835875706570312576018784414757548039201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afcb06b748994d1a
  have hBridge2 : q11EdgeS002G010082P02AtanP3 = N3.frac (147804528679007957374539986393510490891403010722378459572561849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1c51755b0e8289d4
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147804528679007957374539986393510490891403010722378459572561849 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (78147841655724124249802494514714184201129064835875706570312576018784414757548039201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP3 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (78147841655724124249802494514714184201129064835875706570312576018784414757548039201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78147841655724124249802494514714184201129064835875706570312576018784414757548039201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (78147841655724124249802494514714184201129064835875706570312576018784414757548039201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP3 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 3 q11EdgeS002G010082P02AtanP3 q11EdgeS002G010082P02AtanP4 q11EdgeS002G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6e009579e847eb6 : q11EdgeS002G010082P02AtanP5 = N3.frac (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP5_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP5 = N3.frac (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d6e009579e847eb6
  have hBridge2 : q11EdgeS002G010082P02AtanP4 = N3.frac (78147841655724124249802494514714184201129064835875706570312576018784414757548039201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_afcb06b748994d1a
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78147841655724124249802494514714184201129064835875706570312576018784414757548039201 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP4 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP4 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 4 q11EdgeS002G010082P02AtanP4 q11EdgeS002G010082P02AtanP5 q11EdgeS002G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59c8a41e3f86ace8 : q11EdgeS002G010082P02AtanP6 = N3.frac (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanP6_exact : (q11EdgeS002G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P02AtanP6 = N3.frac (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59c8a41e3f86ace8
  have hBridge2 : q11EdgeS002G010082P02AtanP5 = N3.frac (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d6e009579e847eb6
  have hBridge3 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22994005107 : Int) * (22994005107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (528724270860742081449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P02AtanDown ^ 2) = (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanDown) := pow_two q11EdgeS002G010082P02AtanDown
  have hBridge10 : (q11EdgeS002G010082P02AtanDown ^ 2) = N3.frac (528724270860742081449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41318660598763464802860970728568956056134990047734875289845249669335707733011352897693320215477386882249 : Int) * (528724270860742081449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P02AtanP5 * (q11EdgeS002G010082P02AtanDown ^ 2)) = N3.frac (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P02AtanP5 * (q11EdgeS002G010082P02AtanDown ^ 2)) = q11EdgeS002G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P02AtanDown ^ 2) 5 q11EdgeS002G010082P02AtanP5 q11EdgeS002G010082P02AtanP6 q11EdgeS002G010082P02AtanP5_exact hBridge19
def q11EdgeS002G010082P02AtanSeries : QI := ⟨((21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Rat) / (5005 * 2 ^ 494)), ((21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G010082P02AtanShifted : QI := ⟨((21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Rat) / (5005 * 2 ^ 494)), ((21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G010082P02AtanPositive : QI := ⟨((7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G010082P02AtanValue : QI := ⟨((204418305855 : Rat) / 137438953472), ((817673223421 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e3a0282036c718fc : q11EdgeS002G010082P02AtanSeries.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3032e644506196f4 : q11EdgeS002G010082P02AtanSeries.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanSeries_exact : atser q11EdgeS002G010082P02AtanRatio = q11EdgeS002G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P02AtanRatio q11EdgeS002G010082P02AtanDown q11EdgeS002G010082P02AtanUp q11EdgeS002G010082P02AtanH0 q11EdgeS002G010082P02AtanP6 q11EdgeS002G010082P02AtanSeries
    q11EdgeS002G010082P02AtanDown_exact q11EdgeS002G010082P02AtanUp_exact q11EdgeS002G010082P02AtanH0_exact q11EdgeS002G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02AtanDown = N3.frac (22994005107) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G010082P02AtanUp = N3.frac (91976020429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P02AtanH0 = N3.frac (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db1effad113cd024
  have hBridge7 : q11EdgeS002G010082P02AtanP6 = N3.frac (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_59c8a41e3f86ace8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22994005107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22994005107 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (22994005107 : Int) * (945908510735369665180087406392760695212275474499982595812967107240688098132610471556458399758256333031807272229003397 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (21750225126603854406683809897301523873539932709743448079534482480715398806655362346210882682874393687148469211073443384138348479 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) = N3.frac (21750225126603854406683809897301523873539932709743448079534482480715398806655362346210882682874393687148469211073443384138348479) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22994005107 : Int) * (21846178698023685757027809989983591830515156879328532510970684469077100829558878525797002476712550073958353653448452930298801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) = N3.frac (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat)) = N3.frac (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21750225126603854406683809897301523873539932709743448079534482480715398806655362346210882682874393687148469211073443384138348479 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) - ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat))) = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21750225126603854406683809897301523873539932709743448079534482480715398806655362346210882682874393687148469211073443384138348479 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (502331144550791241104060624050708329397068995724186459288075452209244440051630789379368906194820024971591611612705834840539745229976707 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (21364207099610784763311624810901218544588421282340844565744437798921551266655655874713846034299621668574298921683940302703219221704698738234395627256067 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) + ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat))) = N3.frac (21364207099610784763311624810901218544588421282340844565744437798921551266655655874713846034299621668574298921683940302703219221704698738234395627256067) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((91976020429 : Int) * 274877906944 - (22994005107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G010082P02AtanUp - q11EdgeS002G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((21364207099610784763311624810901218544588421282340844565744437798921551266655655874713846034299621668574298921683940302703219221704698738234395627256067 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) + ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P02AtanUp - q11EdgeS002G010082P02AtanDown)) = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P02AtanSeries.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3a0282036c718fc
  have hBridge52 : q11EdgeS002G010082P02AtanSeries.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3032e644506196f4
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) - ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat))) = q11EdgeS002G010082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanH0) + ((q11EdgeS002G010082P02AtanDown * q11EdgeS002G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P02AtanUp - q11EdgeS002G010082P02AtanDown)) = q11EdgeS002G010082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e07731e72d4c02b3 : q11EdgeS002G010082P02AtanShifted.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a7839a3f9ddb3eb : q11EdgeS002G010082P02AtanShifted.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanShifted_exact : atanS q11EdgeS002G010082P02AtanReduced = q11EdgeS002G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P02AtanReduced q11EdgeS002G010082P02AtanRatio q11EdgeS002G010082P02AtanIndex q11EdgeS002G010082P02AtanSeries q11EdgeS002G010082P02AtanShifted
    q11EdgeS002G010082P02AtanIndex_exact q11EdgeS002G010082P02AtanRatio_exact q11EdgeS002G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02AtanSeries.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3a0282036c718fc
  have hBridge5 : q11EdgeS002G010082P02AtanSeries.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3032e644506196f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P02AtanSeries.lo) = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P02AtanSeries.hi) = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P02AtanShifted.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e07731e72d4c02b3
  have hBridge17 : q11EdgeS002G010082P02AtanShifted.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a7839a3f9ddb3eb
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P02AtanSeries.lo) = q11EdgeS002G010082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P02AtanSeries.hi) = q11EdgeS002G010082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2af59cc54fd0b400 : q11EdgeS002G010082P02AtanPositive.lo = N3.frac (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef4999f04aaa4934 : q11EdgeS002G010082P02AtanPositive.hi = N3.frac (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P02AtanPositive_exact : atanP q11EdgeS002G010082P02AtanMagnitude = q11EdgeS002G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P02AtanMagnitude q11EdgeS002G010082P02AtanReduced q11EdgeS002G010082P02AtanShifted q11EdgeS002G010082P02AtanPositive
    q11EdgeS002G010082P02AtanReduced_exact q11EdgeS002G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02AtanMagnitude = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (15226057381002304021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13952371747002304020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P02AtanShifted.lo = N3.frac (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e07731e72d4c02b3
  have hBridge24 : q11EdgeS002G010082P02AtanShifted.hi = N3.frac (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a7839a3f9ddb3eb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (21364207099843605743477993610081977946731106894785002966399799519990918207257198251482329657099467185938931667004363753624138403820368541828073473865987 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P02AtanShifted.hi) = N3.frac (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (21364207099610397968330320701645568417907902236927208822617730175347899448557454756495006278591799554516528910264712177162277438211871522630568545191677 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P02AtanShifted.lo) = N3.frac (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P02AtanPositive.lo = N3.frac (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2af59cc54fd0b400
  have hBridge46 : q11EdgeS002G010082P02AtanPositive.hi = N3.frac (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef4999f04aaa4934
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P02AtanShifted.hi) = q11EdgeS002G010082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P02AtanShifted.lo) = q11EdgeS002G010082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P02AtanValue_exact : atanI q11EdgeS002G010082P02AtanArgument = q11EdgeS002G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P02AtanArgument q11EdgeS002G010082P02AtanMagnitude q11EdgeS002G010082P02AtanPositive q11EdgeS002G010082P02AtanValue
    q11EdgeS002G010082P02AtanMagnitude_exact q11EdgeS002G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02AtanArgument = N3.frac (15226057381002304021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (15226057381002304021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15226057381002304021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P02AtanPositive.lo = N3.frac (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2af59cc54fd0b400
  have hBridge10 : q11EdgeS002G010082P02AtanPositive.hi = N3.frac (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef4999f04aaa4934
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1635346446840 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4577018789449077575433593548119990986143721553460419705665967626598486330147773712996044665102373759218217029574612690978313858531895132790897939245709442032894738432 rfl
  have hInt13 : (7262095692922507802363447413154667128191299258600443729765929736800041551539198237433441400346146041014656213249895884660044922894795360630686660569222136650974525257 : Int) * 1099511627776 < ((1635346446840 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 305591052529529023961685869103383188941195229051511734974682555565571655100015952223371599220369151923949779882462355144097740928991700945971539154290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P02AtanPositive.lo) = N3.frac (1635346446840) 1099511627776 := root129_rdn_cert (1635346446840 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1635346446842 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4585130494977827804515724686150227803824795760370721540419249745083843055227507614824991334064531054026928711154427902423154740921082134235411145078469607343075098623 rfl
  have hInt17 : (7262095692926955887698752050736531473307248522848460055593252310837170505745188954297846807202539172374170095199020653759477165130109014578292144482708325885576841399 : Int) * 1099511627776 ≤ (1635346446842 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297479347000778794879554731073146371260121022141209900221400437080214930020282050394424930258211857115238098302647143699256858539804699501458333321530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G010082P02AtanPositive.hi) = N3.frac (1635346446842) 1099511627776 := root129_rup_cert (1635346446842 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P02AtanValue.lo = N3.frac (204418305855) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G010082P02AtanValue.hi = N3.frac (817673223421) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635346446840 : Int) * 137438953472 = (204418305855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P02AtanPositive.lo) = q11EdgeS002G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635346446842 : Int) * 549755813888 = (817673223421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P02AtanPositive.hi) = q11EdgeS002G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P02 : EV := ⟨⟨((-242986053107 : Rat) / 549755813888), ((-485972106211 : Rat) / 1099511627776)⟩, ⟨((1412281677287 : Rat) / 2199023255552), ((1412281677289 : Rat) / 2199023255552)⟩, ⟨((204418305855 : Rat) / 137438953472), ((817673223421 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G010082P02AtU_exact : edge q11EdgeS002G010082P02U q11EdgeS002G010082Y = q11EdgeS002G010082P02 := by
  refine q11Edge082_exact q11EdgeS002G010082P02U q11EdgeS002G010082Y q11EdgeS002G010082P02LogArgument q11EdgeS002G010082P02AtanArgument q11EdgeS002G010082P02LogValue q11EdgeS002G010082P02AtanValue q11EdgeS002G010082P02
    q11EdgeS002G010082P02LogArgument_exact q11EdgeS002G010082P02AtanArgument_exact q11EdgeS002G010082P02LogValue_exact q11EdgeS002G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P02U = N3.frac (15226057381002304021) (8038669054133645000) := rfl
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
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (15226057381002304021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15226057381002304021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P02LogValue.lo = N3.frac (1412281677287) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P02LogValue.hi = N3.frac (1412281677289) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1412281677287 : Int) * (2199023255552 : Int) = (1412281677287 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) = N3.frac (1412281677287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1412281677289 : Int) * (2199023255552 : Int) = (1412281677289 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) = N3.frac (1412281677289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P02AtanValue.lo = N3.frac (204418305855) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G010082P02AtanValue.hi = N3.frac (817673223421) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1412281677287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786741578265 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-786741578265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3535444038745216910159249408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15226057381002304021 : Int) * (-786741578265 : Int) * (3535444038745216910159249408000 : Int) = (-2395794482936641018616579140713 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-2395794482936641018616579140713) (3535444038745216910159249408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1726291034543562944413696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (204418305855 : Int) * (1726291034543562944413696 : Int) = (406819780459580604796875 : Int) * 1607733810826729 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.lo) = N3.frac (406819780459580604796875) (1726291034543562944413696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3535444038745216910159249408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1726291034543562944413696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3535444038745216910159249408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2395794482936641018616579140713 : Int) * 1726291034543562944413696 + (406819780459580604796875 : Int) * 3535444038745216910159249408000) * (3535444038745216910159249408000 : Int) = (-1562627572555419939992579140713 : Int) * 3535444038745216910159249408000 * 1726291034543562944413696 := rfl
  have hBridge57 : ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.lo)) = N3.frac (-1562627572555419939992579140713) (3535444038745216910159249408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1412281677289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786741578263 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-786741578263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15226057381002304021 : Int) * (-786741578263 : Int) * (17677220193726084550796247040000 : Int) = (-11978972414652752978320891095523 : Int) * 8038669054133645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-11978972414652752978320891095523) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (817673223421 : Int) * (6905164138174251777654784 : Int) = (1627279121840312552990625 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.hi) = N3.frac (1627279121840312552990625) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17677220193726084550796247040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11978972414652752978320891095523 : Int) * 6905164138174251777654784 + (1627279121840312552990625 : Int) * 17677220193726084550796247040000) * (17677220193726084550796247040000 : Int) = (-7813137862741552842664891095523 : Int) * 17677220193726084550796247040000 * 6905164138174251777654784 := rfl
  have hBridge77 : ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.hi)) = N3.frac (-7813137862741552842664891095523) (17677220193726084550796247040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3535444038745216910159249408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-485972106214 : Int) * 3535444038745216910159249408000 ≤ (-1562627572555419939992579140713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2674361355890716593238638067712 rfl
  have hInt80 : (-1562627572555419939992579140713 : Int) * 1099511627776 < ((-485972106214 : Int)+1) * 3535444038745216910159249408000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861082682854500316920611340287 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.lo))) = N3.frac (-485972106214) 1099511627776 := root129_rdn_cert (-485972106214 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17677220193726084550796247040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-485972106211 : Int)-1) * 17677220193726084550796247040000 < (-7813137862741552842664891095523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17101549322051645569608976433151 rfl
  have hInt84 : (-7813137862741552842664891095523 : Int) * 1099511627776 ≤ (-485972106211 : Int) * 17677220193726084550796247040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 575670871674438981187270606848 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.hi))) = N3.frac (-485972106211) 1099511627776 := root129_rup_cert (-485972106211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P02.g.lo = N3.frac (-242986053107) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-485972106214 : Int) * 549755813888 = (-242986053107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.lo))) = q11EdgeS002G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P02.g.hi = N3.frac (-485972106211) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-485972106211 : Int) * 1099511627776 = (-485972106211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P02AtanValue.hi))) = q11EdgeS002G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P02.l.lo = N3.frac (1412281677287) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412281677287 : Int) * 2199023255552 = (1412281677287 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.lo) = q11EdgeS002G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P02.l.hi = N3.frac (1412281677289) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1412281677289 : Int) * 2199023255552 = (1412281677289 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P02LogValue.hi) = q11EdgeS002G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P02.a.lo = N3.frac (204418305855) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (204418305855 : Int) * 137438953472 = (204418305855 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G010082P02AtanValue.lo = q11EdgeS002G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P02.a.hi = N3.frac (817673223421) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817673223421 : Int) * 549755813888 = (817673223421 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G010082P02AtanValue.hi = q11EdgeS002G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P02_exact : edge (q11EdgeS002G010082X - pinnedEdge 2) q11EdgeS002G010082Y = q11EdgeS002G010082P02 := by
  rw [q11EdgeS002G010082P02U_exact]
  exact q11EdgeS002G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
