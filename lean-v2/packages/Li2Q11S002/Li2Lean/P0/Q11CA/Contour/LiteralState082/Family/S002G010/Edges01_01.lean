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
def q11EdgeS002G010082P01U : Rat := ((8115445506384504823 : Rat) / 4019334527066822500)
def q11EdgeS002G010082P01LogArgument : Rat := ((66266024540660947400849194834910261329 : Rat) / 16155050040471477691865380246506250000)
def q11EdgeS002G010082P01AtanArgument : Rat := ((8115445506384504823 : Rat) / 636842817000000000)
theorem q11EdgeS002G010082P01U_exact : q11EdgeS002G010082X - pinnedEdge 1 = q11EdgeS002G010082P01U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 32 - (12 : Int) * 8038669054133645000) * (4019334527066822500 : Int) = (8115445506384504823 : Int) * 8038669054133645000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G010082X - pinnedEdge 1) = N3.frac (8115445506384504823) (4019334527066822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082P01U = N3.frac (8115445506384504823) (4019334527066822500) := rfl
  have hInt9 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8115445506384504823 : Int) * 4019334527066822500 = (8115445506384504823 : Int) * 4019334527066822500 := rfl
  have hBridge12 : (q11EdgeS002G010082X - pinnedEdge 1) = q11EdgeS002G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082P01LogArgument_exact : q11EdgeS002G010082P01U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082P01LogArgument := by
  have hBridge1 : q11EdgeS002G010082P01U = N3.frac (8115445506384504823) (4019334527066822500) := rfl
  have hInt2 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8115445506384504823 : Int) * (8115445506384504823 : Int) * (16155050040471477691865380246506250000 : Int) = (65860455767096451911849194834910261329 : Int) * 4019334527066822500 * 4019334527066822500 := rfl
  have hBridge6 : (q11EdgeS002G010082P01U * q11EdgeS002G010082P01U) = N3.frac (65860455767096451911849194834910261329) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01U ^ 2) = (q11EdgeS002G010082P01U * q11EdgeS002G010082P01U) := pow_two q11EdgeS002G010082P01U
  have hBridge8 : (q11EdgeS002G010082P01U ^ 2) = N3.frac (65860455767096451911849194834910261329) (16155050040471477691865380246506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((65860455767096451911849194834910261329 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 16155050040471477691865380246506250000) * (16155050040471477691865380246506250000 : Int) = (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082P01U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082P01LogArgument = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := rfl
  have hInt23 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 = (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 := rfl
  have hBridge26 : ((q11EdgeS002G010082P01U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082P01AtanArgument_exact : q11EdgeS002G010082P01U / q11EdgeS002G010082Y = q11EdgeS002G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G010082P01U = N3.frac (8115445506384504823) (4019334527066822500) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8115445506384504823 : Int) * 1607733810826729 * (636842817000000000 : Int) = (8115445506384504823 : Int) * 4019334527066822500 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082P01U / q11EdgeS002G010082Y) = N3.frac (8115445506384504823) (636842817000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082P01AtanArgument = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hInt10 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8115445506384504823 : Int) * 636842817000000000 = (8115445506384504823 : Int) * 636842817000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082P01U / q11EdgeS002G010082Y) = q11EdgeS002G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082P01LogK : Int := 2
def q11EdgeS002G010082P01LogDown : Rat := ((1127515302125 : Rat) / 1099511627776)
def q11EdgeS002G010082P01LogUp : Rat := ((563757651063 : Rat) / 549755813888)
def q11EdgeS002G010082P01LogY : Rat := ((28003674349 : Rat) / 2227026929901)
theorem q11EdgeS002G010082P01LogK_exact : logRed q11EdgeS002G010082P01LogArgument = q11EdgeS002G010082P01LogK := by
  have hBridge1 : q11EdgeS002G010082P01LogArgument = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := rfl
  have hInt2 : (16155050040471477691865380246506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2370881273297858714229191737782527231 : Int) * 66266024540660947400849194834910261329 + (9725062828388752544297175113348883963 : Int) * 16155050040471477691865380246506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082P01LogArgument.num = (66266024540660947400849194834910261329 : Int) ∧ q11EdgeS002G010082P01LogArgument.den = (16155050040471477691865380246506250000 : Nat) := N3.canonical hInt2 (-2370881273297858714229191737782527231) (9725062828388752544297175113348883963) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 66266024540660947400849194834910261329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66266024540660947400849194834910261329 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66266024540660947400849194834910261329 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16155050040471477691865380246506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16155050040471477691865380246506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16155050040471477691865380246506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66266024540660947400849194834910261329 : Int) * 1 * (64620200161885910767461520986025000000 : Int) = (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082P01LogArgument / pow2z (2 : Int)) = N3.frac (66266024540660947400849194834910261329) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66266024540660947400849194834910261329 : Int) * 3 ≤ (4 : Int) * 64620200161885910767461520986025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59682727025560800867298499439369216013 rfl
  have hBridge42 : (q11EdgeS002G010082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt45 : (2 : Int) * 64620200161885910767461520986025000000 ≤ (66266024540660947400849194834910261329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69557673298211020667624542532680783987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66266024540660947400849194834910261329 : Int) - (Nat.log2 16155050040471477691865380246506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G010082P01LogDown_exact : rdn (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK) = q11EdgeS002G010082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogArgument = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := rfl
  have hInt10 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66266024540660947400849194834910261329 : Int) * 1 * (64620200161885910767461520986025000000 : Int) = (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK) = N3.frac (66266024540660947400849194834910261329) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64620200161885910767461520986025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127515302125 : Int) * 64620200161885910767461520986025000000 ≤ (66266024540660947400849194834910261329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39714386866847123761147246931210074304 rfl
  have hInt18 : (66266024540660947400849194834910261329 : Int) * 1099511627776 < ((1127515302125 : Int)+1) * 64620200161885910767461520986025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24905813295038787006314274054814925695 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK)) = N3.frac (1127515302125) 1099511627776 := root129_rdn_cert (1127515302125 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P01LogDown = N3.frac (1127515302125) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127515302125 : Int) * 1099511627776 = (1127515302125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK)) = q11EdgeS002G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P01LogUp_exact : rup (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK) = q11EdgeS002G010082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogArgument = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := rfl
  have hInt10 : (16155050040471477691865380246506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66266024540660947400849194834910261329 : Int) * 1 * (64620200161885910767461520986025000000 : Int) = (66266024540660947400849194834910261329 : Int) * 16155050040471477691865380246506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK) = N3.frac (66266024540660947400849194834910261329) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64620200161885910767461520986025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127515302126 : Int)-1) * 64620200161885910767461520986025000000 < (66266024540660947400849194834910261329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39714386866847123761147246931210074303 rfl
  have hInt18 : (66266024540660947400849194834910261329 : Int) * 1099511627776 ≤ (1127515302126 : Int) * 64620200161885910767461520986025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24905813295038787006314274054814925696 rfl
  have hBridge19 : (rup (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK)) = N3.frac (1127515302126) 1099511627776 := root129_rup_cert (1127515302126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082P01LogUp = N3.frac (563757651063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127515302126 : Int) * 549755813888 = (563757651063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082P01LogArgument / pow2z q11EdgeS002G010082P01LogK)) = q11EdgeS002G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082P01LogY_exact : logCoordinate q11EdgeS002G010082P01LogDown = q11EdgeS002G010082P01LogY := by
  have hBridge1 : q11EdgeS002G010082P01LogDown = N3.frac (1127515302125) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1127515302125 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28003674349 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082P01LogDown - (1 : Rat)) = N3.frac (28003674349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1127515302125 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227026929901 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082P01LogDown + (1 : Rat)) = N3.frac (2227026929901) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28003674349 : Int) * 1099511627776 * (2227026929901 : Int) = (28003674349 : Int) * 1099511627776 * (2227026929901 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082P01LogDown - (1 : Rat)) / (q11EdgeS002G010082P01LogDown + (1 : Rat))) = N3.frac (28003674349) (2227026929901) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082P01LogDown = ((q11EdgeS002G010082P01LogDown - (1 : Rat)) / (q11EdgeS002G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082P01LogDown = N3.frac (28003674349) (2227026929901) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt23 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28003674349 : Int) * 2227026929901 = (28003674349 : Int) * 2227026929901 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082P01LogDown = q11EdgeS002G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082P01LogH0 : Rat := ((18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724 : Rat) / 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895)
def q11EdgeS002G010082P01LogH1 : Rat := ((1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629 : Rat) / 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895)
def q11EdgeS002G010082P01LogH2 : Rat := ((149125543913902025998750773304637181541802977181082833523206519302375458464 : Rat) / 745543506893197665879931514220200592595033991380242392143020182276593901895)
def q11EdgeS002G010082P01LogH3 : Rat := ((30068063839501252022286886985724126158755086467119 : Rat) / 210450562309688133381808071357543952361131151003253)
def q11EdgeS002G010082P01LogH4 : Rat := ((673619706957289047058420 : Rat) / 6061793156838556582951979)
def q11EdgeS002G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P01LogP1 : Rat := ((784205777044840573801 : Rat) / 4959648946504273567869801)
def q11EdgeS002G010082P01LogP2 : Rat := ((614978700750502203039488773812802927587601 : Rat) / 24598117672560950655016527821011630795456887779601)
def q11EdgeS002G010082P01LogP3 : Rat := ((482269849888074061091840043673851655256173363604137681533041401 : Rat) / 121998028400705072598534247781487369697369198589494209623403302554351729401)
def q11EdgeS002G010082P01LogP4 : Rat := ((378198802376775738907975266335109208010147974973326762233139026102120954761528935201 : Rat) / 605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201)
def q11EdgeS002G010082P01LogP5 : Rat := ((296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001 : Rat) / 3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001)
def q11EdgeS002G010082P01LogP6 : Rat := ((232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801 : Rat) / 14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801)
theorem q11EdgeS002G010082P01LogH6_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 6 0 = q11EdgeS002G010082P01LogH6 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082P01LogH5_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 5 1 = q11EdgeS002G010082P01LogH5 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4959648946504273567869801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH6)) = q11EdgeS002G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 5 0 q11EdgeS002G010082P01LogH6 q11EdgeS002G010082P01LogH5 q11EdgeS002G010082P01LogH6_exact hBridge32
theorem q11EdgeS002G010082P01LogH4_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 4 2 = q11EdgeS002G010082P01LogH4 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH4 = N3.frac (673619706957289047058420) (6061793156838556582951979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54556138411547009246567811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (1 : Int) * (54556138411547009246567811 : Int) = (784205777044840573801 : Int) * 4959648946504273567869801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH5) = N3.frac (784205777044840573801) (54556138411547009246567811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54556138411547009246567811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6061793156838556582951979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54556138411547009246567811 + (784205777044840573801 : Int) * 9) * (6061793156838556582951979 : Int) = (673619706957289047058420 : Int) * 9 * 54556138411547009246567811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH5)) = N3.frac (673619706957289047058420) (6061793156838556582951979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6061793156838556582951979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6061793156838556582951979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (673619706957289047058420 : Int) * 6061793156838556582951979 = (673619706957289047058420 : Int) * 6061793156838556582951979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH5)) = q11EdgeS002G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 4 1 q11EdgeS002G010082P01LogH5 q11EdgeS002G010082P01LogH4 q11EdgeS002G010082P01LogH5_exact hBridge32
theorem q11EdgeS002G010082P01LogH3_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 3 3 = q11EdgeS002G010082P01LogH3 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH3 = N3.frac (30068063839501252022286886985724126158755086467119) (210450562309688133381808071357543952361131151003253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH4 = N3.frac (673619706957289047058420) (6061793156838556582951979) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6061793156838556582951979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30064366044241161911686867336791993194447307286179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (673619706957289047058420 : Int) * (30064366044241161911686867336791993194447307286179 : Int) = (528256465727158657145664133161852043968454420 : Int) * 4959648946504273567869801 * 6061793156838556582951979 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH4) = N3.frac (528256465727158657145664133161852043968454420) (30064366044241161911686867336791993194447307286179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30064366044241161911686867336791993194447307286179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (210450562309688133381808071357543952361131151003253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30064366044241161911686867336791993194447307286179 + (528256465727158657145664133161852043968454420 : Int) * 7) * (210450562309688133381808071357543952361131151003253 : Int) = (30068063839501252022286886985724126158755086467119 : Int) * 7 * 30064366044241161911686867336791993194447307286179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH4)) = N3.frac (30068063839501252022286886985724126158755086467119) (210450562309688133381808071357543952361131151003253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210450562309688133381808071357543952361131151003253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (210450562309688133381808071357543952361131151003253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30068063839501252022286886985724126158755086467119 : Int) * 210450562309688133381808071357543952361131151003253 = (30068063839501252022286886985724126158755086467119 : Int) * 210450562309688133381808071357543952361131151003253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH4)) = q11EdgeS002G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 3 2 q11EdgeS002G010082P01LogH4 q11EdgeS002G010082P01LogH3 q11EdgeS002G010082P01LogH4_exact hBridge32
theorem q11EdgeS002G010082P01LogH2_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 2 4 = q11EdgeS002G010082P01LogH2 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH2 = N3.frac (149125543913902025998750773304637181541802977181082833523206519302375458464) (745543506893197665879931514220200592595033991380242392143020182276593901895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH3 = N3.frac (30068063839501252022286886985724126158755086467119) (210450562309688133381808071357543952361131151003253) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (210450562309688133381808071357543952361131151003253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149108701378639533175986302844040118519006798276048478428604036455318780379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (30068063839501252022286886985724126158755086467119 : Int) * (149108701378639533175986302844040118519006798276048478428604036455318780379 : Int) = (3368507052498564552894092119412604559235781006871018920496569411335617 : Int) * 4959648946504273567869801 * 210450562309688133381808071357543952361131151003253 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH3) = N3.frac (3368507052498564552894092119412604559235781006871018920496569411335617) (149108701378639533175986302844040118519006798276048478428604036455318780379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149108701378639533175986302844040118519006798276048478428604036455318780379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (745543506893197665879931514220200592595033991380242392143020182276593901895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149108701378639533175986302844040118519006798276048478428604036455318780379 + (3368507052498564552894092119412604559235781006871018920496569411335617 : Int) * 5) * (745543506893197665879931514220200592595033991380242392143020182276593901895 : Int) = (149125543913902025998750773304637181541802977181082833523206519302375458464 : Int) * 5 * 149108701378639533175986302844040118519006798276048478428604036455318780379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH3)) = N3.frac (149125543913902025998750773304637181541802977181082833523206519302375458464) (745543506893197665879931514220200592595033991380242392143020182276593901895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (745543506893197665879931514220200592595033991380242392143020182276593901895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (745543506893197665879931514220200592595033991380242392143020182276593901895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149125543913902025998750773304637181541802977181082833523206519302375458464 : Int) * 745543506893197665879931514220200592595033991380242392143020182276593901895 = (149125543913902025998750773304637181541802977181082833523206519302375458464 : Int) * 745543506893197665879931514220200592595033991380242392143020182276593901895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH3)) = q11EdgeS002G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 2 3 q11EdgeS002G010082P01LogH3 q11EdgeS002G010082P01LogH2 q11EdgeS002G010082P01LogH3_exact hBridge32
theorem q11EdgeS002G010082P01LogH1_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 1 5 = q11EdgeS002G010082P01LogH1 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH1 = N3.frac (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629) (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH2 = N3.frac (149125543913902025998750773304637181541802977181082833523206519302375458464) (745543506893197665879931514220200592595033991380242392143020182276593901895) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (745543506893197665879931514220200592595033991380242392143020182276593901895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (149125543913902025998750773304637181541802977181082833523206519302375458464 : Int) * (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) = (116945113042236034357710141395394263438252065895658184529317679738676383125434844307866202101664 : Int) * 4959648946504273567869801 * 745543506893197665879931514220200592595033991380242392143020182276593901895 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH2) = N3.frac (116945113042236034357710141395394263438252065895658184529317679738676383125434844307866202101664) (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 + (116945113042236034357710141395394263438252065895658184529317679738676383125434844307866202101664 : Int) * 3) * (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) = (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629 : Int) * 3 * 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH2)) = N3.frac (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629) (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629 : Int) * 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 = (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629 : Int) * 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH2)) = q11EdgeS002G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 1 4 q11EdgeS002G010082P01LogH2 q11EdgeS002G010082P01LogH1 q11EdgeS002G010082P01LogH2_exact hBridge32
theorem q11EdgeS002G010082P01LogH0_exact : hsum (q11EdgeS002G010082P01LogY ^ 2) 0 6 = q11EdgeS002G010082P01LogH0 := by
  have hBridge1 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt2 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge6 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge8 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082P01LogH0 = N3.frac (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724) (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082P01LogH1 = N3.frac (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629) (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895) := rfl
  have hInt19 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (784205777044840573801 : Int) * (1232661634625025376825777330109048515044804194554845170976517308823717543183646580762108986844492629 : Int) * (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) = (966660375014481384277441252158205988961354392520497527727868502151353359605126435554247639188032775144723542841075012829 : Int) * 4959648946504273567869801 * 3697634068535949422374258859902959362344097827466848538375963973431936600401563437753403361927172895 := rfl
  have hBridge23 : ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH1) = N3.frac (966660375014481384277441252158205988961354392520497527727868502151353359605126435554247639188032775144723542841075012829) (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 + (966660375014481384277441252158205988961354392520497527727868502151353359605126435554247639188032775144723542841075012829 : Int) * 1) * (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) = (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724 : Int) * 1 * 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH1)) = N3.frac (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724) (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724 : Int) * 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 = (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724 : Int) * 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082P01LogY ^ 2) * q11EdgeS002G010082P01LogH1)) = q11EdgeS002G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 0 5 q11EdgeS002G010082P01LogH1 q11EdgeS002G010082P01LogH0 q11EdgeS002G010082P01LogH1_exact hBridge32
theorem q11EdgeS002G010082P01LogP0_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P01LogP0 := by
  have hBridge1 : q11EdgeS002G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082P01LogP1_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P01LogP1 := by
  have hBridge1 : q11EdgeS002G010082P01LogP1 = N3.frac (784205777044840573801) (4959648946504273567869801) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (784205777044840573801 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 1 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP0 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (784205777044840573801 : Int) * 4959648946504273567869801 = (784205777044840573801 : Int) * 4959648946504273567869801 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP0 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 0 q11EdgeS002G010082P01LogP0 q11EdgeS002G010082P01LogP1 q11EdgeS002G010082P01LogP0_exact hBridge19
theorem q11EdgeS002G010082P01LogP2_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P01LogP2 := by
  have hBridge1 : q11EdgeS002G010082P01LogP2 = N3.frac (614978700750502203039488773812802927587601) (24598117672560950655016527821011630795456887779601) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP1 = N3.frac (784205777044840573801) (4959648946504273567869801) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24598117672560950655016527821011630795456887779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (784205777044840573801 : Int) * (784205777044840573801 : Int) * (24598117672560950655016527821011630795456887779601 : Int) = (614978700750502203039488773812802927587601 : Int) * 4959648946504273567869801 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP1 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (614978700750502203039488773812802927587601) (24598117672560950655016527821011630795456887779601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24598117672560950655016527821011630795456887779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24598117672560950655016527821011630795456887779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614978700750502203039488773812802927587601 : Int) * 24598117672560950655016527821011630795456887779601 = (614978700750502203039488773812802927587601 : Int) * 24598117672560950655016527821011630795456887779601 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP1 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 1 q11EdgeS002G010082P01LogP1 q11EdgeS002G010082P01LogP2 q11EdgeS002G010082P01LogP1_exact hBridge19
theorem q11EdgeS002G010082P01LogP3_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P01LogP3 := by
  have hBridge1 : q11EdgeS002G010082P01LogP3 = N3.frac (482269849888074061091840043673851655256173363604137681533041401) (121998028400705072598534247781487369697369198589494209623403302554351729401) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP2 = N3.frac (614978700750502203039488773812802927587601) (24598117672560950655016527821011630795456887779601) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (24598117672560950655016527821011630795456887779601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121998028400705072598534247781487369697369198589494209623403302554351729401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (614978700750502203039488773812802927587601 : Int) * (784205777044840573801 : Int) * (121998028400705072598534247781487369697369198589494209623403302554351729401 : Int) = (482269849888074061091840043673851655256173363604137681533041401 : Int) * 24598117672560950655016527821011630795456887779601 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP2 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (482269849888074061091840043673851655256173363604137681533041401) (121998028400705072598534247781487369697369198589494209623403302554351729401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121998028400705072598534247781487369697369198589494209623403302554351729401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121998028400705072598534247781487369697369198589494209623403302554351729401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482269849888074061091840043673851655256173363604137681533041401 : Int) * 121998028400705072598534247781487369697369198589494209623403302554351729401 = (482269849888074061091840043673851655256173363604137681533041401 : Int) * 121998028400705072598534247781487369697369198589494209623403302554351729401 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP2 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 2 q11EdgeS002G010082P01LogP2 q11EdgeS002G010082P01LogP3 q11EdgeS002G010082P01LogP2_exact hBridge19
theorem q11EdgeS002G010082P01LogP4_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P01LogP4 := by
  have hBridge1 : q11EdgeS002G010082P01LogP4 = N3.frac (378198802376775738907975266335109208010147974973326762233139026102120954761528935201) (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP3 = N3.frac (482269849888074061091840043673851655256173363604137681533041401) (121998028400705072598534247781487369697369198589494209623403302554351729401) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (121998028400705072598534247781487369697369198589494209623403302554351729401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482269849888074061091840043673851655256173363604137681533041401 : Int) * (784205777044840573801 : Int) * (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 : Int) = (378198802376775738907975266335109208010147974973326762233139026102120954761528935201 : Int) * 121998028400705072598534247781487369697369198589494209623403302554351729401 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP3 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (378198802376775738907975266335109208010147974973326762233139026102120954761528935201) (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378198802376775738907975266335109208010147974973326762233139026102120954761528935201 : Int) * 605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 = (378198802376775738907975266335109208010147974973326762233139026102120954761528935201 : Int) * 605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP3 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 3 q11EdgeS002G010082P01LogP3 q11EdgeS002G010082P01LogP4 q11EdgeS002G010082P01LogP3_exact hBridge19
theorem q11EdgeS002G010082P01LogP5_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P01LogP5 := by
  have hBridge1 : q11EdgeS002G010082P01LogP5 = N3.frac (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001) (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP4 = N3.frac (378198802376775738907975266335109208010147974973326762233139026102120954761528935201) (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (378198802376775738907975266335109208010147974973326762233139026102120954761528935201 : Int) * (784205777044840573801 : Int) * (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 : Int) = (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001 : Int) * 605067393033155360024878722529575168383579644494575215370612286561589625520255835268738731951719201 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP4 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001) (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001 : Int) * 3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 = (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001 : Int) * 3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP4 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 4 q11EdgeS002G010082P01LogP4 q11EdgeS002G010082P01LogP5 q11EdgeS002G010082P01LogP4_exact hBridge19
theorem q11EdgeS002G010082P01LogP6_exact : (q11EdgeS002G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P01LogP6 := by
  have hBridge1 : q11EdgeS002G010082P01LogP6 = N3.frac (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801) (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801) := rfl
  have hBridge2 : q11EdgeS002G010082P01LogP5 = N3.frac (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001) (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001) := rfl
  have hBridge3 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hInt4 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge8 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge10 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge9.trans hBridge8
  have hInt11 : (3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (296585685695307516394503501962035630925034811838107968480655204801840494744572068371895776751477387269001 : Int) * (784205777044840573801 : Int) * (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 : Int) = (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801 : Int) * 3000921858420976217488148716164180305158784978414935012223657540785595851919084458155800537344395987852546677060997279749001 * 4959648946504273567869801 := rfl
  have hBridge15 : (q11EdgeS002G010082P01LogP5 * (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801) (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801 : Int) * 14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 = (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801 : Int) * 14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 := rfl
  have hBridge19 : (q11EdgeS002G010082P01LogP5 * (q11EdgeS002G010082P01LogY ^ 2)) = q11EdgeS002G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01LogY ^ 2) 5 q11EdgeS002G010082P01LogP5 q11EdgeS002G010082P01LogP6 q11EdgeS002G010082P01LogP5_exact hBridge19
def q11EdgeS002G010082P01LogPositive : QI := ⟨((1551899770203 : Rat) / 1099511627776), ((1551899770205 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P01LogPositive_exact : logPos q11EdgeS002G010082P01LogArgument q11EdgeS002G010082P01LogK = q11EdgeS002G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082P01LogArgument q11EdgeS002G010082P01LogK q11EdgeS002G010082P01LogDown q11EdgeS002G010082P01LogUp q11EdgeS002G010082P01LogY q11EdgeS002G010082P01LogH0 q11EdgeS002G010082P01LogP6 q11EdgeS002G010082P01LogPositive
    q11EdgeS002G010082P01LogDown_exact q11EdgeS002G010082P01LogUp_exact q11EdgeS002G010082P01LogY_exact q11EdgeS002G010082P01LogH0_exact q11EdgeS002G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01LogDown = N3.frac (1127515302125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082P01LogUp = N3.frac (563757651063) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G010082P01LogY = N3.frac (28003674349) (2227026929901) := rfl
  have hBridge7 : q11EdgeS002G010082P01LogH0 = N3.frac (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724) (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895) := rfl
  have hBridge8 : q11EdgeS002G010082P01LogP6 = N3.frac (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801) (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1127515302125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127515302124 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227026929901 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227026929900 rfl
  have hInt15 : (0 : Int) * 2227026929901 ≤ (28003674349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28003674349 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G010082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28003674349 : Int) * (18339933572947646921589630706699926737514869555817123350005635062191903781754010148498779753632719069651818861137824451256724 : Int) * (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) = (513585527359117940418028355725595480819524408586317000891521751596558435648580868223400959444605114577931784202839687539322922692572676 : Int) * 2227026929901 * 18338966912572632440205353265447768531525908201424602852477907193689752428394405022063225505993531036876674137594983376243895 := rfl
  have hBridge21 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0) = N3.frac (513585527359117940418028355725595480819524408586317000891521751596558435648580868223400959444605114577931784202839687539322922692572676) (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (513585527359117940418028355725595480819524408586317000891521751596558435648580868223400959444605114577931784202839687539322922692572676 : Int) * (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) = (1027171054718235880836056711451190961639048817172634001783043503193116871297161736446801918889210229155863568405679375078645845385145352 : Int) * 1 * 40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) = N3.frac (1027171054718235880836056711451190961639048817172634001783043503193116871297161736446801918889210229155863568405679375078645845385145352) (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33145997476950545875635061584825729313283793065612482314403597019423055290399599720180971626542719319334588883978547708680749912380069324779889822859914056868701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28003674349 : Int) * (232584208111065488475832483973636928161733760378237879010984553175584457762983253695303989046404070872921679038395297180042801 : Int) * (33145997476950545875635061584825729313283793065612482314403597019423055290399599720180971626542719319334588883978547708680749912380069324779889822859914056868701 : Int) = (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 2227026929901 * 14883518933659241493800583045806270081708717282418154380092293856119733757398009265277889811509926559655060665738962893721679081293604093879527818801 := rfl
  have hBridge31 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) = N3.frac (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549) (33145997476950545875635061584825729313283793065612482314403597019423055290399599720180971626542719319334588883978547708680749912380069324779889822859914056868701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227026929901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28003674349 : Int) * (28003674349 : Int) * (4959648946504273567869801 : Int) = (784205777044840573801 : Int) * 2227026929901 * 2227026929901 := rfl
  have hBridge36 : (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) = N3.frac (784205777044840573801) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G010082P01LogY ^ 2) = (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogY) := pow_two q11EdgeS002G010082P01LogY
  have hBridge38 : (q11EdgeS002G010082P01LogY ^ 2) = N3.frac (784205777044840573801) (4959648946504273567869801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4959648946504273567869801 - (784205777044840573801 : Int) * 1) * (4959648946504273567869801 : Int) = (4958864740727228727296000 : Int) * 1 * 4959648946504273567869801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2)) = N3.frac (4958864740727228727296000) (4959648946504273567869801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33145997476950545875635061584825729313283793065612482314403597019423055290399599720180971626542719319334588883978547708680749912380069324779889822859914056868701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4959648946504273567869801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33140756524821129687246692137671299728358554163158402827104811900875363023085920812124289197892268621397950816634554058761489282125573737324571254732615581696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4958864740727228727296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 4959648946504273567869801 * (33140756524821129687246692137671299728358554163158402827104811900875363023085920812124289197892268621397950816634554058761489282125573737324571254732615581696000 : Int) = (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 33145997476950545875635061584825729313283793065612482314403597019423055290399599720180971626542719319334588883978547708680749912380069324779889822859914056868701 * (4958864740727228727296000 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))) = N3.frac (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549) (33140756524821129687246692137671299728358554163158402827104811900875363023085920812124289197892268621397950816634554058761489282125573737324571254732615581696000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33140756524821129687246692137671299728358554163158402827104811900875363023085920812124289197892268621397950816634554058761489282125573737324571254732615581696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * (16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 : Int) = (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 1 * 33140756524821129687246692137671299728358554163158402827104811900875363023085920812124289197892268621397950816634554058761489282125573737324571254732615581696000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2)))) = N3.frac (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549) (16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G010082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G010082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G010082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((563757651063 : Int) * 1099511627776 - (1127515302125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127515302125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1127515302125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1127515302125 : Int) = (1 : Int) * 1099511627776 * (1127515302125 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) / q11EdgeS002G010082P01LogDown) = N3.frac (1) (1127515302125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1027171054718235880836056711451190961639048817172634001783043503193116871297161736446801918889210229155863568405679375078645845385145352 : Int) * 16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 - (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395) * (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) = (4584242093344072958986844756965903630891060860907457958043538914002692921684697501417804373450887194033693050352216201892034046282630610733753763388204991445761 : Int) * 40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 * 16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) = N3.frac (4584242093344072958986844756965903630891060860907457958043538914002692921684697501417804373450887194033693050352216201892034046282630610733753763388204991445761) (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4584242093344072958986844756965903630891060860907457958043538914002692921684697501417804373450887194033693050352216201892034046282630610733753763388204991445761 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) * (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Int) = (981406721146321191063149100145051714657675190541389839800132313864978448628514928392685641430830001677428020674968141061298125279850095163143477265656807111961842050626006233 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogK : Rat) * L2.lo)) = N3.frac (981406721146321191063149100145051714657675190541389839800132313864978448628514928392685641430830001677428020674968141061298125279850095163143477265656807111961842050626006233) (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1027171054718235880836056711451190961639048817172634001783043503193116871297161736446801918889210229155863568405679375078645845385145352 : Int) * 16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 + (6513212422662322362689825237873490037401899428871372630280073620998340972940328063223743779816162650193214861973521369762996621085811549 : Int) * 40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395) * (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) = (4584242093344072958986988047639202201983040037062691174824361755790128091882563663037466336952291881251083972715372157470338297009594028203888549313868879299839 : Int) * 40841373180862650300984245840735289054835422472659390005082080867992491910891951155051001267326210699821816820607762672175573058844204395 * 16570378262410564843623346068835649864179277081579201413552405950437681511542960406062144598946134310698975408317277029380744641062786868662285627366307790848000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) = N3.frac (4584242093344072958986988047639202201983040037062691174824361755790128091882563663037466336952291881251083972715372157470338297009594028203888549313868879299839) (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127515302125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4584242093344072958986988047639202201983040037062691174824361755790128091882563663037466336952291881251083972715372157470338297009594028203888549313868879299839 : Int) * 1127515302125 + (1 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) * (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) = (4584242093505732991931098556182742122108443052205359873616475912126484577014124153367315096003060396414935303774475879602441194231892949073791998700977251091711 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 * 1127515302125 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) / q11EdgeS002G010082P01LogDown)) = N3.frac (4584242093505732991931098556182742122108443052205359873616475912126484577014124153367315096003060396414935303774475879602441194231892949073791998700977251091711) (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4584242093505732991931098556182742122108443052205359873616475912126484577014124153367315096003060396414935303774475879602441194231892949073791998700977251091711 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000) * (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Int) = (981406721146937875150173034017235975666041187111260926731684747237165239424518573652005479824255440868539049096748058330225831452534735791906350409486738641031819939885568807 : Int) * 182274160886516213279856806757192148505972047897371215549076465454814496626972564466683590588407477417688729491490047323188191051690655555285141901029385699328000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) / q11EdgeS002G010082P01LogDown)) + ((q11EdgeS002G010082P01LogK : Rat) * L2.hi)) = N3.frac (981406721146937875150173034017235975666041187111260926731684747237165239424518573652005479824255440868539049096748058330225831452534735791906350409486738641031819939885568807) (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551899770203 : Int) * 695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 ≤ (981406721146321191063149100145051714657675190541389839800132313864978448628514928392685641430830001677428020674968141061298125279850095163143477265656807111961842050626006233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355037708609987731878667779270207029155748338088650691258815963413092379193872498467510683279162936633827408863535140654977385542811247430513851547255297883205913043751927808 rfl
  have hInt114 : (981406721146321191063149100145051714657675190541389839800132313864978448628514928392685641430830001677428020674968141061298125279850095163143477265656807111961842050626006233 : Int) * 1099511627776 < ((1551899770203 : Int)+1) * 695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340283034517896992852231294357997883052702162008132815321828512351428253080650528825441246150492052294733723535032239575690457519363189349596095279791614116794086956248072191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogK : Rat) * L2.lo))) = N3.frac (1551899770203) 1099511627776 := root129_rdn_cert (1551899770203 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551899770205 : Int)-1) * 695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 < (981406721146937875150173034017235975666041187111260926731684747237165239424518573652005479824255440868539049096748058330225831452534735791906350409486738641031819939885568807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337768289829344978424068255558146159454689148581484296425054680488114501623770617739024095355699557681903404050282320418641708125287586137446491158564438315316226156220383231 rfl
  have hInt118 : (981406721146937875150173034017235975666041187111260926731684747237165239424518573652005479824255440868539049096748058330225831452534735791906350409486738641031819939885568807 : Int) * 1099511627776 ≤ (1551899770205 : Int) * 695320743127884724730899073628204912208450500096783506580644475764520632274523027292951929429654988928561132398567380230667843062174436780109946827046912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357552453298539746306830818070058752753761351515299210155589795276406130650752409553927834073955431246657728348285059812026134936886850642663455668482473684683773843779616768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) / q11EdgeS002G010082P01LogDown)) + ((q11EdgeS002G010082P01LogK : Rat) * L2.hi))) = N3.frac (1551899770205) 1099511627776 := root129_rup_cert (1551899770205 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G010082P01LogPositive.lo = N3.frac (1551899770203) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G010082P01LogPositive.hi = N3.frac (1551899770205) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551899770203 : Int) * 1099511627776 = (1551899770203 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogK : Rat) * L2.lo))) = q11EdgeS002G010082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551899770205 : Int) * 1099511627776 = (1551899770205 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G010082P01LogY * q11EdgeS002G010082P01LogP6) / ((1 : Rat) - (q11EdgeS002G010082P01LogY ^ 2))))) + ((q11EdgeS002G010082P01LogUp - q11EdgeS002G010082P01LogDown) / q11EdgeS002G010082P01LogDown)) + ((q11EdgeS002G010082P01LogK : Rat) * L2.hi))) = q11EdgeS002G010082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G010082P01LogValue : QI := ⟨((1551899770203 : Rat) / 1099511627776), ((1551899770205 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G010082P01LogValue_exact : logI q11EdgeS002G010082P01LogArgument = q11EdgeS002G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082P01LogArgument q11EdgeS002G010082P01LogK q11EdgeS002G010082P01LogPositive q11EdgeS002G010082P01LogValue q11EdgeS002G010082P01LogK_exact q11EdgeS002G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01LogArgument = N3.frac (66266024540660947400849194834910261329) (16155050040471477691865380246506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16155050040471477691865380246506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16155050040471477691865380246506249999 rfl
  have hInt7 : (0 : Int) * 16155050040471477691865380246506250000 < (66266024540660947400849194834910261329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66266024540660947400849194834910261328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P01LogPositive.lo = N3.frac (1551899770203) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G010082P01LogPositive.hi = N3.frac (1551899770205) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G010082P01LogValue.lo = N3.frac (1551899770203) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G010082P01LogValue.hi = N3.frac (1551899770205) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1551899770203 : Int) * 1099511627776 = (1551899770203 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G010082P01LogPositive.lo = q11EdgeS002G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1551899770205 : Int) * 1099511627776 = (1551899770205 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G010082P01LogPositive.hi = q11EdgeS002G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082P01AtanMagnitude : Rat := ((8115445506384504823 : Rat) / 636842817000000000)
def q11EdgeS002G010082P01AtanReduced : Rat := ((636842817000000000 : Rat) / 8115445506384504823)
def q11EdgeS002G010082P01AtanRatio : Rat := ((636842817000000000 : Rat) / 8115445506384504823)
def q11EdgeS002G010082P01AtanDown : Rat := ((43140951523 : Rat) / 549755813888)
def q11EdgeS002G010082P01AtanUp : Rat := ((86281903047 : Rat) / 1099511627776)
def q11EdgeS002G010082P01AtanIndex : Nat := 0
theorem q11EdgeS002G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082P01AtanArgument = q11EdgeS002G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082P01AtanArgument = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (636842817000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636842816999999999 rfl
  have hInt5 : (0 : Int) * 636842817000000000 ≤ (8115445506384504823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8115445506384504823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082P01AtanMagnitude = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hInt8 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8115445506384504823 : Int) * 636842817000000000 = (8115445506384504823 : Int) * 636842817000000000 := rfl
  have hBridge11 : q11EdgeS002G010082P01AtanArgument = q11EdgeS002G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082P01AtanMagnitude = q11EdgeS002G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G010082P01AtanMagnitude = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (636842817000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636842816999999999 rfl
  have hInt5 : (1 : Int) * 636842817000000000 < (8115445506384504823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7478602689384504822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (636842817000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 636842817000000000 * (8115445506384504823 : Int) = (636842817000000000 : Int) * 1 * (8115445506384504823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082P01AtanMagnitude) = N3.frac (636842817000000000) (8115445506384504823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082P01AtanReduced = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hInt14 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (636842817000000000 : Int) * 8115445506384504823 = (636842817000000000 : Int) * 8115445506384504823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082P01AtanMagnitude) = q11EdgeS002G010082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082P01AtanIndex_exact : atIdx q11EdgeS002G010082P01AtanReduced = q11EdgeS002G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G010082P01AtanReduced = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8115445506384504823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8115445506384504822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (636842817000000000 : Int) * 8 < (1 : Int) * 8115445506384504823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3020702970384504822 rfl
  have hBridge13 : q11EdgeS002G010082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082P01AtanIndex]
theorem q11EdgeS002G010082P01AtanRatio_exact : (q11EdgeS002G010082P01AtanReduced - (q11EdgeS002G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082P01AtanReduced * ((q11EdgeS002G010082P01AtanIndex : Rat) / 4)) = q11EdgeS002G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G010082P01AtanReduced = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((636842817000000000 : Int) * 1 - (0 : Int) * 8115445506384504823) * (8115445506384504823 : Int) = (636842817000000000 : Int) * 8115445506384504823 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082P01AtanReduced - ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (636842817000000000) (8115445506384504823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (636842817000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8115445506384504823 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082P01AtanReduced * ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082P01AtanReduced * ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (636842817000000000 : Int) * 1 * (8115445506384504823 : Int) = (636842817000000000 : Int) * 8115445506384504823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P01AtanReduced - ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P01AtanReduced * ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (636842817000000000) (8115445506384504823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082P01AtanRatio = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hInt35 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8115445506384504823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (636842817000000000 : Int) * 8115445506384504823 = (636842817000000000 : Int) * 8115445506384504823 := rfl
  have hBridge38 : ((q11EdgeS002G010082P01AtanReduced - ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082P01AtanReduced * ((q11EdgeS002G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082P01AtanDown_exact : rdn q11EdgeS002G010082P01AtanRatio = q11EdgeS002G010082P01AtanDown := by
  have hBridge1 : q11EdgeS002G010082P01AtanRatio = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hInt2 : 0 < (8115445506384504823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (86281903046 : Int) * 8115445506384504823 ≤ (636842817000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159065857194609142 rfl
  have hInt4 : (636842817000000000 : Int) * 1099511627776 < ((86281903046 : Int)+1) * 8115445506384504823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7956379649189895680 rfl
  have hBridge5 : (rdn q11EdgeS002G010082P01AtanRatio) = N3.frac (86281903046) 1099511627776 := root129_rdn_cert (86281903046 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86281903046 : Int) * 549755813888 = (43140951523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082P01AtanRatio) = q11EdgeS002G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082P01AtanUp_exact : rup q11EdgeS002G010082P01AtanRatio = q11EdgeS002G010082P01AtanUp := by
  have hBridge1 : q11EdgeS002G010082P01AtanRatio = N3.frac (636842817000000000) (8115445506384504823) := rfl
  have hInt2 : 0 < (8115445506384504823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((86281903047 : Int)-1) * 8115445506384504823 < (636842817000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159065857194609141 rfl
  have hInt4 : (636842817000000000 : Int) * 1099511627776 ≤ (86281903047 : Int) * 8115445506384504823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7956379649189895681 rfl
  have hBridge5 : (rup q11EdgeS002G010082P01AtanRatio) = N3.frac (86281903047) 1099511627776 := root129_rup_cert (86281903047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082P01AtanUp = N3.frac (86281903047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86281903047 : Int) * 1099511627776 = (86281903047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082P01AtanRatio) = q11EdgeS002G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082P01AtanH0 : Rat := ((8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G010082P01AtanH1 : Rat := ((9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G010082P01AtanH2 : Rat := ((19047889985940411436143157859663211453429010089233248815414206688005986237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G010082P01AtanH3 : Rat := ((8999947445064319134312446142282230848263375126895 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G010082P01AtanH4 : Rat := ((3307795728655441706266223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082P01AtanP1 : Rat := ((1861141698309836019529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G010082P01AtanP2 : Rat := ((3463848421187620675071526799481574869381841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G010082P01AtanP3 : Rat := ((6446712733296972526855111115894149513031467867411485712233972889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G010082P01AtanP4 : Rat := ((11998245884963972399222125850601168897606903925003115101328716745734055220253460549281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G010082P01AtanP5 : Rat := ((22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G010082P01AtanP6 : Rat := ((41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G010082P01AtanH6_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 6 0 = q11EdgeS002G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082P01AtanH5_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 5 1 = q11EdgeS002G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1861141698309836019529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH6)) = q11EdgeS002G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 5 0 q11EdgeS002G010082P01AtanH6 q11EdgeS002G010082P01AtanH5 q11EdgeS002G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_87bd570a87b3b391 : q11EdgeS002G010082P01AtanH4 = N3.frac (3307795728655441706266223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanH4_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 4 2 = q11EdgeS002G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH4 = N3.frac (3307795728655441706266223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87bd570a87b3b391
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1861141698309836019529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1861141698309836019529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH5) = N3.frac (-1861141698309836019529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1861141698309836019529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307795728655441706266223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH5)) = N3.frac (3307795728655441706266223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307795728655441706266223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307795728655441706266223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH5)) = q11EdgeS002G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 4 1 q11EdgeS002G010082P01AtanH5 q11EdgeS002G010082P01AtanH4 q11EdgeS002G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9bf6b4f562b9810 : q11EdgeS002G010082P01AtanH3 = N3.frac (8999947445064319134312446142282230848263375126895) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanH3_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 3 3 = q11EdgeS002G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH3 = N3.frac (8999947445064319134312446142282230848263375126895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a9bf6b4f562b9810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH4 = N3.frac (3307795728655441706266223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_87bd570a87b3b391
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1861141698309836019529 : Int) * (3307795728655441706266223 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6156276560091810296121965735681476551101068967 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH4) = N3.frac (-6156276560091810296121965735681476551101068967) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6156276560091810296121965735681476551101068967 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8999947445064319134312446142282230848263375126895 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH4)) = N3.frac (8999947445064319134312446142282230848263375126895) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8999947445064319134312446142282230848263375126895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8999947445064319134312446142282230848263375126895 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH4)) = q11EdgeS002G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 3 2 q11EdgeS002G010082P01AtanH4 q11EdgeS002G010082P01AtanH3 q11EdgeS002G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_15f004c014f75627 : q11EdgeS002G010082P01AtanH2 = N3.frac (19047889985940411436143157859663211453429010089233248815414206688005986237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanH2_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 2 4 = q11EdgeS002G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH2 = N3.frac (19047889985940411436143157859663211453429010089233248815414206688005986237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_15f004c014f75627
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH3 = N3.frac (8999947445064319134312446142282230848263375126895) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a9bf6b4f562b9810
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1861141698309836019529 : Int) * (8999947445064319134312446142282230848263375126895 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16750177472606276525197078113740620153092796324612543099262092073132455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH3) = N3.frac (-16750177472606276525197078113740620153092796324612543099262092073132455) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16750177472606276525197078113740620153092796324612543099262092073132455 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19047889985940411436143157859663211453429010089233248815414206688005986237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH3)) = N3.frac (19047889985940411436143157859663211453429010089233248815414206688005986237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19047889985940411436143157859663211453429010089233248815414206688005986237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19047889985940411436143157859663211453429010089233248815414206688005986237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH3)) = q11EdgeS002G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 2 3 q11EdgeS002G010082P01AtanH3 q11EdgeS002G010082P01AtanH2 q11EdgeS002G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f51a7b5f3af131c : q11EdgeS002G010082P01AtanH1 = N3.frac (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanH1_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 1 5 = q11EdgeS002G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH1 = N3.frac (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f51a7b5f3af131c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH2 = N3.frac (19047889985940411436143157859663211453429010089233248815414206688005986237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_15f004c014f75627
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1861141698309836019529 : Int) * (19047889985940411436143157859663211453429010089233248815414206688005986237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-35450822317652055880752172243174781467614256385182187462399296121247209718903875587796037222373 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH2) = N3.frac (-35450822317652055880752172243174781467614256385182187462399296121247209718903875587796037222373) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-35450822317652055880752172243174781467614256385182187462399296121247209718903875587796037222373 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH2)) = N3.frac (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH2)) = q11EdgeS002G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 1 4 q11EdgeS002G010082P01AtanH2 q11EdgeS002G010082P01AtanH1 q11EdgeS002G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eadbdcddee6e1c76 : q11EdgeS002G010082P01AtanH0 = N3.frac (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanH0_exact : hsum (-q11EdgeS002G010082P01AtanDown ^ 2) 0 6 = q11EdgeS002G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge8 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (-1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082P01AtanH0 = N3.frac (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadbdcddee6e1c76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082P01AtanH1 = N3.frac (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f51a7b5f3af131c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1861141698309836019529 : Int) * (9601521937403641479924912166138984173087556537841122301947104832920408193705470480961114940948507 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17869792844938560353836200518518496655256748870289605698956936991970855412223850118032425899983275080078221296635393203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH1) = N3.frac (-17869792844938560353836200518518496655256748870289605698956936991970855412223850118032425899983275080078221296635393203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17869792844938560353836200518518496655256748870289605698956936991970855412223850118032425899983275080078221296635393203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH1)) = N3.frac (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082P01AtanDown ^ 2)) * q11EdgeS002G010082P01AtanH1)) = q11EdgeS002G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082P01AtanDown ^ 2) 0 5 q11EdgeS002G010082P01AtanH1 q11EdgeS002G010082P01AtanH0 q11EdgeS002G010082P01AtanH1_exact hBridge33
theorem q11EdgeS002G010082P01AtanP0_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_656e7f5d46b427bf : q11EdgeS002G010082P01AtanP1 = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP1_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP1 = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_656e7f5d46b427bf
  have hBridge2 : q11EdgeS002G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP0 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1861141698309836019529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1861141698309836019529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP0 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 0 q11EdgeS002G010082P01AtanP0 q11EdgeS002G010082P01AtanP1 q11EdgeS002G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b42572472e64ba02 : q11EdgeS002G010082P01AtanP2 = N3.frac (3463848421187620675071526799481574869381841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP2_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP2 = N3.frac (3463848421187620675071526799481574869381841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b42572472e64ba02
  have hBridge2 : q11EdgeS002G010082P01AtanP1 = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_656e7f5d46b427bf
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1861141698309836019529 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3463848421187620675071526799481574869381841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP1 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (3463848421187620675071526799481574869381841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3463848421187620675071526799481574869381841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3463848421187620675071526799481574869381841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP1 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 1 q11EdgeS002G010082P01AtanP1 q11EdgeS002G010082P01AtanP2 q11EdgeS002G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f805451ae675c879 : q11EdgeS002G010082P01AtanP3 = N3.frac (6446712733296972526855111115894149513031467867411485712233972889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP3_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP3 = N3.frac (6446712733296972526855111115894149513031467867411485712233972889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f805451ae675c879
  have hBridge2 : q11EdgeS002G010082P01AtanP2 = N3.frac (3463848421187620675071526799481574869381841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b42572472e64ba02
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3463848421187620675071526799481574869381841 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6446712733296972526855111115894149513031467867411485712233972889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP2 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (6446712733296972526855111115894149513031467867411485712233972889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6446712733296972526855111115894149513031467867411485712233972889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6446712733296972526855111115894149513031467867411485712233972889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP2 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 2 q11EdgeS002G010082P01AtanP2 q11EdgeS002G010082P01AtanP3 q11EdgeS002G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1ae521d022471ae : q11EdgeS002G010082P01AtanP4 = N3.frac (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP4_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP4 = N3.frac (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1ae521d022471ae
  have hBridge2 : q11EdgeS002G010082P01AtanP3 = N3.frac (6446712733296972526855111115894149513031467867411485712233972889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f805451ae675c879
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6446712733296972526855111115894149513031467867411485712233972889 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP3 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP3 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 3 q11EdgeS002G010082P01AtanP3 q11EdgeS002G010082P01AtanP4 q11EdgeS002G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3331a68315f5df6f : q11EdgeS002G010082P01AtanP5 = N3.frac (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP5_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP5 = N3.frac (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3331a68315f5df6f
  have hBridge2 : q11EdgeS002G010082P01AtanP4 = N3.frac (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b1ae521d022471ae
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11998245884963972399222125850601168897606903925003115101328716745734055220253460549281 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP4 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP4 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 4 q11EdgeS002G010082P01AtanP4 q11EdgeS002G010082P01AtanP5 q11EdgeS002G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3b6a43467110e00b : q11EdgeS002G010082P01AtanP6 = N3.frac (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanP6_exact : (q11EdgeS002G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G010082P01AtanP6 = N3.frac (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b6a43467110e00b
  have hBridge2 : q11EdgeS002G010082P01AtanP5 = N3.frac (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3331a68315f5df6f
  have hBridge3 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43140951523 : Int) * (43140951523 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1861141698309836019529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082P01AtanDown ^ 2) = (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanDown) := pow_two q11EdgeS002G010082P01AtanDown
  have hBridge10 : (q11EdgeS002G010082P01AtanDown ^ 2) = N3.frac (1861141698309836019529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22330435723080849006240842424504357372332660810452322380848861862237632884528055617727668618214858982908649 : Int) * (1861141698309836019529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082P01AtanP5 * (q11EdgeS002G010082P01AtanDown ^ 2)) = N3.frac (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082P01AtanP5 * (q11EdgeS002G010082P01AtanDown ^ 2)) = q11EdgeS002G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082P01AtanDown ^ 2) 5 q11EdgeS002G010082P01AtanP5 q11EdgeS002G010082P01AtanP6 q11EdgeS002G010082P01AtanP5_exact hBridge19
def q11EdgeS002G010082P01AtanSeries : QI := ⟨((1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Rat) / (45045 * 2 ^ 507)), ((1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G010082P01AtanShifted : QI := ⟨((1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Rat) / (45045 * 2 ^ 507)), ((1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G010082P01AtanPositive : QI := ⟨((537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G010082P01AtanValue : QI := ⟨((1641003379641 : Rat) / 1099511627776), ((1641003379643 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e8b3a83132fc11f6 : q11EdgeS002G010082P01AtanSeries.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7af7bb68b2403d62 : q11EdgeS002G010082P01AtanSeries.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanSeries_exact : atser q11EdgeS002G010082P01AtanRatio = q11EdgeS002G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082P01AtanRatio q11EdgeS002G010082P01AtanDown q11EdgeS002G010082P01AtanUp q11EdgeS002G010082P01AtanH0 q11EdgeS002G010082P01AtanP6 q11EdgeS002G010082P01AtanSeries
    q11EdgeS002G010082P01AtanDown_exact q11EdgeS002G010082P01AtanUp_exact q11EdgeS002G010082P01AtanH0_exact q11EdgeS002G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01AtanDown = N3.frac (43140951523) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G010082P01AtanUp = N3.frac (86281903047) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082P01AtanH0 = N3.frac (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eadbdcddee6e1c76
  have hBridge7 : q11EdgeS002G010082P01AtanP6 = N3.frac (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3b6a43467110e00b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (43140951523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43140951523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43140951523 : Int) * (8719919101267501149761163732089329300759226231748127847385256608333560404634997575069195258783295617425199601833804122957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (376185607232262994957193127594131514869637265958835947010053697645033527230350694895282706029791596193518890101311045571165468413511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) = N3.frac (376185607232262994957193127594131514869637265958835947010053697645033527230350694895282706029791596193518890101311045571165468413511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43140951523 : Int) * (41560105065653322429544251235636014384658170340582948843088292172168481885756865891065479316008384468878015471692467248787006321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) = N3.frac (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat)) = N3.frac (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((376185607232262994957193127594131514869637265958835947010053697645033527230350694895282706029791596193518890101311045571165468413511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) - ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat))) = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((376185607232262994957193127594131514869637265958835947010053697645033527230350694895282706029791596193518890101311045571165468413511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1792942477928136715256857125539906146641468801588965395600060946208380846821940575570868041990676912233412567664728708344185420246555576883 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1478036604039100382108142432947923996754554994703693140224704772282115495510462028965252715293310710368685656710559899064606387491684227412279186440027917387 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) + ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat))) = N3.frac (1478036604039100382108142432947923996754554994703693140224704772282115495510462028965252715293310710368685656710559899064606387491684227412279186440027917387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((86281903047 : Int) * 549755813888 - (43140951523 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G010082P01AtanUp - q11EdgeS002G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1478036604039100382108142432947923996754554994703693140224704772282115495510462028965252715293310710368685656710559899064606387491684227412279186440027917387 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) + ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P01AtanUp - q11EdgeS002G010082P01AtanDown)) = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082P01AtanSeries.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8b3a83132fc11f6
  have hBridge52 : q11EdgeS002G010082P01AtanSeries.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7af7bb68b2403d62
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) - ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat))) = q11EdgeS002G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanH0) + ((q11EdgeS002G010082P01AtanDown * q11EdgeS002G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G010082P01AtanUp - q11EdgeS002G010082P01AtanDown)) = q11EdgeS002G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1f51e5f1b1dd002 : q11EdgeS002G010082P01AtanShifted.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_faf2876d59654f34 : q11EdgeS002G010082P01AtanShifted.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanShifted_exact : atanS q11EdgeS002G010082P01AtanReduced = q11EdgeS002G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082P01AtanReduced q11EdgeS002G010082P01AtanRatio q11EdgeS002G010082P01AtanIndex q11EdgeS002G010082P01AtanSeries q11EdgeS002G010082P01AtanShifted
    q11EdgeS002G010082P01AtanIndex_exact q11EdgeS002G010082P01AtanRatio_exact q11EdgeS002G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01AtanSeries.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e8b3a83132fc11f6
  have hBridge5 : q11EdgeS002G010082P01AtanSeries.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7af7bb68b2403d62
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082P01AtanSeries.lo) = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082P01AtanSeries.hi) = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082P01AtanShifted.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1f51e5f1b1dd002
  have hBridge17 : q11EdgeS002G010082P01AtanShifted.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf2876d59654f34
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082P01AtanSeries.lo) = q11EdgeS002G010082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082P01AtanSeries.hi) = q11EdgeS002G010082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4190c8d47c2cd09a : q11EdgeS002G010082P01AtanPositive.lo = N3.frac (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5b6cc7c236a164a : q11EdgeS002G010082P01AtanPositive.hi = N3.frac (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082P01AtanPositive_exact : atanP q11EdgeS002G010082P01AtanMagnitude = q11EdgeS002G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082P01AtanMagnitude q11EdgeS002G010082P01AtanReduced q11EdgeS002G010082P01AtanShifted q11EdgeS002G010082P01AtanPositive
    q11EdgeS002G010082P01AtanReduced_exact q11EdgeS002G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01AtanMagnitude = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (636842817000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636842816999999999 rfl
  have hInt7 : (1 : Int) * 636842817000000000 < (8115445506384504823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7478602689384504822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082P01AtanShifted.lo = N3.frac (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1f51e5f1b1dd002
  have hBridge24 : q11EdgeS002G010082P01AtanShifted.hi = N3.frac (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_faf2876d59654f34
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1478036604056265807333848471773923025955730919537976050788223281253117781307132545319639475835097720672945299757544079254103916950708330691633866714884099147 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P01AtanShifted.hi) = N3.frac (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1478036604039087957016770390960487266734675003154096914845909760751923987088104804885984239245122004253154661319558121515512470921735402207316877809880118197 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P01AtanShifted.lo) = N3.frac (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082P01AtanPositive.lo = N3.frac (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4190c8d47c2cd09a
  have hBridge46 : q11EdgeS002G010082P01AtanPositive.hi = N3.frac (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5b6cc7c236a164a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082P01AtanShifted.hi) = q11EdgeS002G010082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082P01AtanShifted.lo) = q11EdgeS002G010082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082P01AtanValue_exact : atanI q11EdgeS002G010082P01AtanArgument = q11EdgeS002G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082P01AtanArgument q11EdgeS002G010082P01AtanMagnitude q11EdgeS002G010082P01AtanPositive q11EdgeS002G010082P01AtanValue
    q11EdgeS002G010082P01AtanMagnitude_exact q11EdgeS002G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01AtanArgument = N3.frac (8115445506384504823) (636842817000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (636842817000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636842816999999999 rfl
  have hInt7 : (0 : Int) * 636842817000000000 ≤ (8115445506384504823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8115445506384504823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082P01AtanPositive.lo = N3.frac (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4190c8d47c2cd09a
  have hBridge10 : q11EdgeS002G010082P01AtanPositive.hi = N3.frac (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5b6cc7c236a164a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641003379641 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307973464981619649104751717555193497903471979632207329552607596459832165974315312609066237604384345005327137373737645239954914346866269995946081185393745742201263275114496 rfl
  have hInt13 : (537271896522010236034995105207324733713415967603586005083239328325039523621545516395938418144622003349876423597711713439769544197802519825543574550967083537228788323538721 : Int) * 1099511627776 < ((1641003379641 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52011593447779058255463443317851433277188764908832351702946260170759501162033723828230884731602844347362537153913583760558248058185994481805831718081454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G010082P01AtanPositive.lo) = N3.frac (1641003379641) 1099511627776 := root129_rdn_cert (1641003379641 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641003379643 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 308234040012869042928854063414409355851236899908285453565962649032976219618857616678520119634673399154638146025406497483395334711043248355725566665901887210190240871350271 rfl
  have hInt17 : (537271896522337877529964396970064908082527832828725291627690787269706578759601005947982810894022462605621538024813439657120750558969464944627503829350605604666070837274847 : Int) * 1099511627776 ≤ (1641003379643 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51751018416529664431361097458635575329423844632754227689591207597615447517491419758777002701313790198051528502244731517117827694009016122026346237573312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G010082P01AtanPositive.hi) = N3.frac (1641003379643) 1099511627776 := root129_rup_cert (1641003379643 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082P01AtanValue.lo = N3.frac (1641003379641) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G010082P01AtanValue.hi = N3.frac (1641003379643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641003379641 : Int) * 1099511627776 = (1641003379641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082P01AtanPositive.lo) = q11EdgeS002G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641003379643 : Int) * 1099511627776 = (1641003379643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082P01AtanPositive.hi) = q11EdgeS002G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082P01 : EV := ⟨⟨((-393295572933 : Rat) / 1099511627776), ((-393295572929 : Rat) / 1099511627776)⟩, ⟨((1551899770203 : Rat) / 2199023255552), ((1551899770205 : Rat) / 2199023255552)⟩, ⟨((1641003379641 : Rat) / 1099511627776), ((1641003379643 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G010082P01AtU_exact : edge q11EdgeS002G010082P01U q11EdgeS002G010082Y = q11EdgeS002G010082P01 := by
  refine q11Edge082_exact q11EdgeS002G010082P01U q11EdgeS002G010082Y q11EdgeS002G010082P01LogArgument q11EdgeS002G010082P01AtanArgument q11EdgeS002G010082P01LogValue q11EdgeS002G010082P01AtanValue q11EdgeS002G010082P01
    q11EdgeS002G010082P01LogArgument_exact q11EdgeS002G010082P01AtanArgument_exact q11EdgeS002G010082P01LogValue_exact q11EdgeS002G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082P01U = N3.frac (8115445506384504823) (4019334527066822500) := rfl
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
  have hInt17 : 0 < (4019334527066822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4019334527066822499 rfl
  have hInt18 : (0 : Int) * 4019334527066822500 ≤ (8115445506384504823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8115445506384504823 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082P01LogValue.lo = N3.frac (1551899770203) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G010082P01LogValue.hi = N3.frac (1551899770205) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1551899770203 : Int) * (2199023255552 : Int) = (1551899770203 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) = N3.frac (1551899770203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1551899770205 : Int) * (2199023255552 : Int) = (1551899770205 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) = N3.frac (1551899770205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082P01AtanValue.lo = N3.frac (1641003379641) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G010082P01AtanValue.hi = N3.frac (1641003379643) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1551899770203 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647123485349 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-647123485349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8115445506384504823 : Int) * (-647123485349 : Int) * (8838610096863042275398123520000 : Int) = (-5251695381251420992787260338227 : Int) * 4019334527066822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-5251695381251420992787260338227) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (1641003379641 : Int) * (13810328276348503555309568 : Int) = (3265816296865921527178125 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.lo) = N3.frac (3265816296865921527178125) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5251695381251420992787260338227 : Int) * 13810328276348503555309568 + (3265816296865921527178125 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (-3161572951257231215393260338227 : Int) * 8838610096863042275398123520000 * 13810328276348503555309568 := rfl
  have hBridge57 : ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.lo)) = N3.frac (-3161572951257231215393260338227) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1551899770205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647123485347 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-647123485347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4019334527066822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8115445506384504823 : Int) * (-647123485347 : Int) * (8838610096863042275398123520000 : Int) = (-5251695381235190101774491328581 : Int) * 4019334527066822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-5251695381235190101774491328581) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (1641003379643 : Int) * (13810328276348503555309568 : Int) = (3265816296869901794784375 : Int) * 1607733810826729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.hi) = N3.frac (3265816296869901794784375) (13810328276348503555309568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13810328276348503555309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5251695381235190101774491328581 : Int) * 13810328276348503555309568 + (3265816296869901794784375 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (-3161572951238452953112491328581 : Int) * 8838610096863042275398123520000 * 13810328276348503555309568 := rfl
  have hBridge77 : ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.hi)) = N3.frac (-3161572951238452953112491328581) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-393295572933 : Int) * 8838610096863042275398123520000 ≤ (-3161572951257231215393260338227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7738238408262418007793596366848 rfl
  have hInt80 : (-3161572951257231215393260338227 : Int) * 1099511627776 < ((-393295572933 : Int)+1) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100371688600624267604527153151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.lo))) = N3.frac (-393295572933) 1099511627776 := root129_rdn_cert (-393295572933 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-393295572929 : Int)-1) * 8838610096863042275398123520000 < (-3161572951238452953112491328581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1869325844806287318528131334143 rfl
  have hInt84 : (-3161572951238452953112491328581 : Int) * 1099511627776 ≤ (-393295572929 : Int) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6969284252056754956869992185856 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.hi))) = N3.frac (-393295572929) 1099511627776 := root129_rup_cert (-393295572929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082P01.g.lo = N3.frac (-393295572933) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-393295572933 : Int) * 1099511627776 = (-393295572933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.lo))) = q11EdgeS002G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082P01.g.hi = N3.frac (-393295572929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-393295572929 : Int) * 1099511627776 = (-393295572929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082P01AtanValue.hi))) = q11EdgeS002G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082P01.l.lo = N3.frac (1551899770203) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1551899770203 : Int) * 2199023255552 = (1551899770203 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.lo) = q11EdgeS002G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082P01.l.hi = N3.frac (1551899770205) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1551899770205 : Int) * 2199023255552 = (1551899770205 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082P01LogValue.hi) = q11EdgeS002G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082P01.a.lo = N3.frac (1641003379641) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1641003379641 : Int) * 1099511627776 = (1641003379641 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G010082P01AtanValue.lo = q11EdgeS002G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082P01.a.hi = N3.frac (1641003379643) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1641003379643 : Int) * 1099511627776 = (1641003379643 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G010082P01AtanValue.hi = q11EdgeS002G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082P01_exact : edge (q11EdgeS002G010082X - pinnedEdge 1) q11EdgeS002G010082Y = q11EdgeS002G010082P01 := by
  rw [q11EdgeS002G010082P01U_exact]
  exact q11EdgeS002G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
