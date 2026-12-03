/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082P02U : Rat := ((593915938008099942469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082P02LogArgument : Rat := ((357358759696976720096166200912001109815961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082P02AtanArgument : Rat := ((593915938008099942469 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082P02U_exact : q11EdgeS003G003082X - pinnedEdge 2 = q11EdgeS003G003082P02U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (16 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (593915938008099942469 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 2) = N3.frac (593915938008099942469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P02U = N3.frac (593915938008099942469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (593915938008099942469 : Int) * 315320765905721405000 = (593915938008099942469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 2) = q11EdgeS003G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P02LogArgument_exact : q11EdgeS003G003082P02U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P02LogArgument := by
  have hBridge1 : q11EdgeS003G003082P02U = N3.frac (593915938008099942469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593915938008099942469 : Int) * (593915938008099942469 : Int) * (99427185411370758423280913475174025000000 : Int) = (352736141420041213858509950912001109815961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082P02U * q11EdgeS003G003082P02U) = N3.frac (352736141420041213858509950912001109815961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02U ^ 2) = (q11EdgeS003G003082P02U * q11EdgeS003G003082P02U) := pow_two q11EdgeS003G003082P02U
  have hBridge8 : (q11EdgeS003G003082P02U ^ 2) = N3.frac (352736141420041213858509950912001109815961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((352736141420041213858509950912001109815961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P02U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P02LogArgument = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 = (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P02U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P02AtanArgument_exact : q11EdgeS003G003082P02U / q11EdgeS003G003082Y = q11EdgeS003G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P02U = N3.frac (593915938008099942469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (593915938008099942469 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (593915938008099942469 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P02U / q11EdgeS003G003082Y) = N3.frac (593915938008099942469) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P02AtanArgument = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (593915938008099942469 : Int) * 67989839512500000000 = (593915938008099942469 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P02U / q11EdgeS003G003082Y) = q11EdgeS003G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P02LogK : Int := 2
def q11EdgeS003G003082P02LogDown : Rat := ((987959454823 : Rat) / 1099511627776)
def q11EdgeS003G003082P02LogUp : Rat := ((123494931853 : Rat) / 137438953472)
def q11EdgeS003G003082P02LogY : Rat := ((-111552172953 : Rat) / 2087471082599)
theorem q11EdgeS003G003082P02LogK_exact : logRed q11EdgeS003G003082P02LogArgument = q11EdgeS003G003082P02LogK := by
  have hBridge1 : q11EdgeS003G003082P02LogArgument = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-37741345126789983965831436177048265870359 : Int) * 357358759696976720096166200912001109815961 + (135649020215177216742629426977030483770799 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P02LogArgument.num = (357358759696976720096166200912001109815961 : Int) ∧ q11EdgeS003G003082P02LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (-37741345126789983965831436177048265870359) (135649020215177216742629426977030483770799) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 357358759696976720096166200912001109815961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (357358759696976720096166200912001109815961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 357358759696976720096166200912001109815961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357358759696976720096166200912001109815961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P02LogArgument / pow2z (2 : Int)) = N3.frac (357358759696976720096166200912001109815961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (397708741645483033693123653900696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397708741645483033693123653900696099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (357358759696976720096166200912001109815961 : Int) * 3 ≤ (4 : Int) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518758687491001974483996012866781070552117 rfl
  have hBridge42 : (q11EdgeS003G003082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (397708741645483033693123653900696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397708741645483033693123653900696099999999 rfl
  have hInt45 : (2 : Int) * 397708741645483033693123653900696100000000 ≤ (357358759696976720096166200912001109815961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276658795799964092902251294934611129447883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 357358759696976720096166200912001109815961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G003082P02LogDown_exact : rdn (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK) = q11EdgeS003G003082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogArgument = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357358759696976720096166200912001109815961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK) = N3.frac (357358759696976720096166200912001109815961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987959454823 : Int) * 397708741645483033693123653900696100000000 ≤ (357358759696976720096166200912001109815961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22524110958645430130739651063520595732736 rfl
  have hInt18 : (357358759696976720096166200912001109815961 : Int) * 1099511627776 < ((987959454823 : Int)+1) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375184630686837603562384002837175504267263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK)) = N3.frac (987959454823) 1099511627776 := root129_rdn_cert (987959454823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P02LogDown = N3.frac (987959454823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987959454823 : Int) * 1099511627776 = (987959454823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK)) = q11EdgeS003G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P02LogUp_exact : rup (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK) = q11EdgeS003G003082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogArgument = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357358759696976720096166200912001109815961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (357358759696976720096166200912001109815961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK) = N3.frac (357358759696976720096166200912001109815961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987959454824 : Int)-1) * 397708741645483033693123653900696100000000 < (357358759696976720096166200912001109815961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22524110958645430130739651063520595732735 rfl
  have hInt18 : (357358759696976720096166200912001109815961 : Int) * 1099511627776 ≤ (987959454824 : Int) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375184630686837603562384002837175504267264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK)) = N3.frac (987959454824) 1099511627776 := root129_rup_cert (987959454824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P02LogUp = N3.frac (123494931853) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987959454824 : Int) * 137438953472 = (123494931853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P02LogArgument / pow2z q11EdgeS003G003082P02LogK)) = q11EdgeS003G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P02LogY_exact : logCoordinate q11EdgeS003G003082P02LogDown = q11EdgeS003G003082P02LogY := by
  have hBridge1 : q11EdgeS003G003082P02LogDown = N3.frac (987959454823) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((987959454823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-111552172953 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P02LogDown - (1 : Rat)) = N3.frac (-111552172953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((987959454823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2087471082599 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P02LogDown + (1 : Rat)) = N3.frac (2087471082599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111552172953 : Int) * 1099511627776 * (2087471082599 : Int) = (-111552172953 : Int) * 1099511627776 * (2087471082599 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P02LogDown - (1 : Rat)) / (q11EdgeS003G003082P02LogDown + (1 : Rat))) = N3.frac (-111552172953) (2087471082599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P02LogDown = ((q11EdgeS003G003082P02LogDown - (1 : Rat)) / (q11EdgeS003G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P02LogDown = N3.frac (-111552172953) (2087471082599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt23 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111552172953 : Int) * 2087471082599 = (-111552172953 : Int) * 2087471082599 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P02LogDown = q11EdgeS003G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P02LogH0 : Rat := ((86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036 : Rat) / 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055)
def q11EdgeS003G003082P02LogH1 : Rat := ((19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727 : Rat) / 59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165)
def q11EdgeS003G003082P02LogH2 : Rat := ((912015946286003884096210205523204080171841938955105540485124395049885938336 : Rat) / 4550776402185149286391612248606177565829812678796679562743429084099719742055)
def q11EdgeS003G003082P02LogH3 : Rat := ((29904897168091884802184498734589655696406209551665 : Rat) / 208869273954542104477794897776967030275243430525611)
def q11EdgeS003G003082P02LogH4 : Rat := ((48044885713172276109204692 : Rat) / 431396016548017066978885299)
def q11EdgeS003G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P02LogP1 : Rat := ((12443887290536024740209 : Rat) / 4357535520687041080594801)
def q11EdgeS003G003082P02LogP2 : Rat := ((154850330899564007003911976609336125941363681 : Rat) / 18988115814049282225254081616087911843203948229601)
def q11EdgeS003G003082P02LogP3 : Rat := ((1926940064616382421689167708133334086648297876855192462675212949329 : Rat) / 82741389130639077934392949974657773924178412341757810231698710619994904401)
def q11EdgeS003G003082P02LogP4 : Rat := ((23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761 : Rat) / 360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201)
def q11EdgeS003G003082P02LogP5 : Rat := ((298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049 : Rat) / 1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001)
def q11EdgeS003G003082P02LogP6 : Rat := ((3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241 : Rat) / 6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801)
theorem q11EdgeS003G003082P02LogH6_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 6 0 = q11EdgeS003G003082P02LogH6 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P02LogH5_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 5 1 = q11EdgeS003G003082P02LogH5 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4357535520687041080594801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH6)) = q11EdgeS003G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 5 0 q11EdgeS003G003082P02LogH6 q11EdgeS003G003082P02LogH5 q11EdgeS003G003082P02LogH6_exact hBridge32
theorem q11EdgeS003G003082P02LogH4_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 4 2 = q11EdgeS003G003082P02LogH4 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH4 = N3.frac (48044885713172276109204692) (431396016548017066978885299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47932890727557451886542811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (1 : Int) * (47932890727557451886542811 : Int) = (12443887290536024740209 : Int) * 4357535520687041080594801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH5) = N3.frac (12443887290536024740209) (47932890727557451886542811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47932890727557451886542811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (431396016548017066978885299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47932890727557451886542811 + (12443887290536024740209 : Int) * 9) * (431396016548017066978885299 : Int) = (48044885713172276109204692 : Int) * 9 * 47932890727557451886542811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH5)) = N3.frac (48044885713172276109204692) (431396016548017066978885299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (431396016548017066978885299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431396016548017066978885299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48044885713172276109204692 : Int) * 431396016548017066978885299 = (48044885713172276109204692 : Int) * 431396016548017066978885299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH5)) = q11EdgeS003G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 4 1 q11EdgeS003G003082P02LogH5 q11EdgeS003G003082P02LogH4 q11EdgeS003G003082P02LogH5_exact hBridge32
theorem q11EdgeS003G003082P02LogH3_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 3 3 = q11EdgeS003G003082P02LogH3 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH3 = N3.frac (29904897168091884802184498734589655696406209551665) (208869273954542104477794897776967030275243430525611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH4 = N3.frac (48044885713172276109204692) (431396016548017066978885299) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (431396016548017066978885299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (48044885713172276109204692 : Int) * (208869273954542104477794897776967030275243430525611 : Int) = (66429460300155591070941909308651371371433762292 : Int) * 4357535520687041080594801 * 431396016548017066978885299 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH4) = N3.frac (66429460300155591070941909308651371371433762292) (208869273954542104477794897776967030275243430525611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208869273954542104477794897776967030275243430525611 + (66429460300155591070941909308651371371433762292 : Int) * 7) * (208869273954542104477794897776967030275243430525611 : Int) = (29904897168091884802184498734589655696406209551665 : Int) * 7 * 208869273954542104477794897776967030275243430525611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH4)) = N3.frac (29904897168091884802184498734589655696406209551665) (208869273954542104477794897776967030275243430525611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29904897168091884802184498734589655696406209551665 : Int) * 208869273954542104477794897776967030275243430525611 = (29904897168091884802184498734589655696406209551665 : Int) * 208869273954542104477794897776967030275243430525611 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH4)) = q11EdgeS003G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 3 2 q11EdgeS003G003082P02LogH4 q11EdgeS003G003082P02LogH3 q11EdgeS003G003082P02LogH4_exact hBridge32
theorem q11EdgeS003G003082P02LogH2_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 2 4 = q11EdgeS003G003082P02LogH2 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH2 = N3.frac (912015946286003884096210205523204080171841938955105540485124395049885938336) (4550776402185149286391612248606177565829812678796679562743429084099719742055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH3 = N3.frac (29904897168091884802184498734589655696406209551665) (208869273954542104477794897776967030275243430525611) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208869273954542104477794897776967030275243430525611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (910155280437029857278322449721235513165962535759335912548685816819943948411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (29904897168091884802184498734589655696406209551665 : Int) * (910155280437029857278322449721235513165962535759335912548685816819943948411 : Int) = (372133169794805363577551160393713401175880639153925587287715645988397985 : Int) * 4357535520687041080594801 * 208869273954542104477794897776967030275243430525611 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH3) = N3.frac (372133169794805363577551160393713401175880639153925587287715645988397985) (910155280437029857278322449721235513165962535759335912548685816819943948411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (910155280437029857278322449721235513165962535759335912548685816819943948411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4550776402185149286391612248606177565829812678796679562743429084099719742055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 910155280437029857278322449721235513165962535759335912548685816819943948411 + (372133169794805363577551160393713401175880639153925587287715645988397985 : Int) * 5) * (4550776402185149286391612248606177565829812678796679562743429084099719742055 : Int) = (912015946286003884096210205523204080171841938955105540485124395049885938336 : Int) * 5 * 910155280437029857278322449721235513165962535759335912548685816819943948411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH3)) = N3.frac (912015946286003884096210205523204080171841938955105540485124395049885938336) (4550776402185149286391612248606177565829812678796679562743429084099719742055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4550776402185149286391612248606177565829812678796679562743429084099719742055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4550776402185149286391612248606177565829812678796679562743429084099719742055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (912015946286003884096210205523204080171841938955105540485124395049885938336 : Int) * 4550776402185149286391612248606177565829812678796679562743429084099719742055 = (912015946286003884096210205523204080171841938955105540485124395049885938336 : Int) * 4550776402185149286391612248606177565829812678796679562743429084099719742055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH3)) = q11EdgeS003G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 2 3 q11EdgeS003G003082P02LogH3 q11EdgeS003G003082P02LogH2 q11EdgeS003G003082P02LogH3_exact hBridge32
theorem q11EdgeS003G003082P02LogH1_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 1 5 = q11EdgeS003G003082P02LogH1 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH1 = N3.frac (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727) (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH2 = N3.frac (912015946286003884096210205523204080171841938955105540485124395049885938336) (4550776402185149286391612248606177565829812678796679562743429084099719742055) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4550776402185149286391612248606177565829812678796679562743429084099719742055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (912015946286003884096210205523204080171841938955105540485124395049885938336 : Int) * (19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055 : Int) = (11349023642754589548869883844063923075503554884047794099256841177882929879694737545131636593752224 : Int) * 4357535520687041080594801 * 4550776402185149286391612248606177565829812678796679562743429084099719742055 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH2) = N3.frac (11349023642754589548869883844063923075503554884047794099256841177882929879694737545131636593752224) (19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055 + (11349023642754589548869883844063923075503554884047794099256841177882929879694737545131636593752224 : Int) * 3) * (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 : Int) = (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727 : Int) * 3 * 19830169819226163968856708683848340797449181109385570674083863118927713079492536935530386021694056055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH2)) = N3.frac (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727) (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727 : Int) * 59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 = (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727 : Int) * 59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH2)) = q11EdgeS003G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 1 4 q11EdgeS003G003082P02LogH2 q11EdgeS003G003082P02LogH1 q11EdgeS003G003082P02LogH2_exact hBridge32
theorem q11EdgeS003G003082P02LogH0_exact : hsum (q11EdgeS003G003082P02LogY ^ 2) 0 6 = q11EdgeS003G003082P02LogH0 := by
  have hBridge1 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt2 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge6 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge8 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P02LogH0 = N3.frac (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036) (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P02LogH1 = N3.frac (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727) (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165) := rfl
  have hInt19 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12443887290536024740209 : Int) * (19864216890154427737503318335380532566675691774037714056381633642461361869131621148165780931475312727 : Int) * (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) = (82396025365281240385980418794784015458961498240371287860265226093633846010378996543325661342827526004316066788529068779981 : Int) * 4357535520687041080594801 * 59490509457678491906570126051545022392347543328156712022251589356783139238477610806591158065082168165 := rfl
  have hBridge23 : ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH1) = N3.frac (82396025365281240385980418794784015458961498240371287860265226093633846010378996543325661342827526004316066788529068779981) (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 + (82396025365281240385980418794784015458961498240371287860265226093633846010378996543325661342827526004316066788529068779981 : Int) * 1) * (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) = (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036 : Int) * 1 * 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH1)) = N3.frac (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036) (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036 : Int) * 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 = (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036 : Int) * 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P02LogY ^ 2) * q11EdgeS003G003082P02LogH1)) = q11EdgeS003G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 0 5 q11EdgeS003G003082P02LogH1 q11EdgeS003G003082P02LogH0 q11EdgeS003G003082P02LogH1_exact hBridge32
theorem q11EdgeS003G003082P02LogP0_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P02LogP0 := by
  have hBridge1 : q11EdgeS003G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P02LogP1_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P02LogP1 := by
  have hBridge1 : q11EdgeS003G003082P02LogP1 = N3.frac (12443887290536024740209) (4357535520687041080594801) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12443887290536024740209 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 1 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP0 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12443887290536024740209 : Int) * 4357535520687041080594801 = (12443887290536024740209 : Int) * 4357535520687041080594801 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP0 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 0 q11EdgeS003G003082P02LogP0 q11EdgeS003G003082P02LogP1 q11EdgeS003G003082P02LogP0_exact hBridge19
theorem q11EdgeS003G003082P02LogP2_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P02LogP2 := by
  have hBridge1 : q11EdgeS003G003082P02LogP2 = N3.frac (154850330899564007003911976609336125941363681) (18988115814049282225254081616087911843203948229601) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP1 = N3.frac (12443887290536024740209) (4357535520687041080594801) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18988115814049282225254081616087911843203948229601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12443887290536024740209 : Int) * (12443887290536024740209 : Int) * (18988115814049282225254081616087911843203948229601 : Int) = (154850330899564007003911976609336125941363681 : Int) * 4357535520687041080594801 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP1 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (154850330899564007003911976609336125941363681) (18988115814049282225254081616087911843203948229601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18988115814049282225254081616087911843203948229601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18988115814049282225254081616087911843203948229601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154850330899564007003911976609336125941363681 : Int) * 18988115814049282225254081616087911843203948229601 = (154850330899564007003911976609336125941363681 : Int) * 18988115814049282225254081616087911843203948229601 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP1 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 1 q11EdgeS003G003082P02LogP1 q11EdgeS003G003082P02LogP2 q11EdgeS003G003082P02LogP1_exact hBridge19
theorem q11EdgeS003G003082P02LogP3_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P02LogP3 := by
  have hBridge1 : q11EdgeS003G003082P02LogP3 = N3.frac (1926940064616382421689167708133334086648297876855192462675212949329) (82741389130639077934392949974657773924178412341757810231698710619994904401) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP2 = N3.frac (154850330899564007003911976609336125941363681) (18988115814049282225254081616087911843203948229601) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (18988115814049282225254081616087911843203948229601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82741389130639077934392949974657773924178412341757810231698710619994904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154850330899564007003911976609336125941363681 : Int) * (12443887290536024740209 : Int) * (82741389130639077934392949974657773924178412341757810231698710619994904401 : Int) = (1926940064616382421689167708133334086648297876855192462675212949329 : Int) * 18988115814049282225254081616087911843203948229601 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP2 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (1926940064616382421689167708133334086648297876855192462675212949329) (82741389130639077934392949974657773924178412341757810231698710619994904401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82741389130639077934392949974657773924178412341757810231698710619994904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82741389130639077934392949974657773924178412341757810231698710619994904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1926940064616382421689167708133334086648297876855192462675212949329 : Int) * 82741389130639077934392949974657773924178412341757810231698710619994904401 = (1926940064616382421689167708133334086648297876855192462675212949329 : Int) * 82741389130639077934392949974657773924178412341757810231698710619994904401 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP2 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 2 q11EdgeS003G003082P02LogP2 q11EdgeS003G003082P02LogP3 q11EdgeS003G003082P02LogP2_exact hBridge19
theorem q11EdgeS003G003082P02LogP4_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P02LogP4 := by
  have hBridge1 : q11EdgeS003G003082P02LogP4 = N3.frac (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761) (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP3 = N3.frac (1926940064616382421689167708133334086648297876855192462675212949329) (82741389130639077934392949974657773924178412341757810231698710619994904401) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (82741389130639077934392949974657773924178412341757810231698710619994904401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1926940064616382421689167708133334086648297876855192462675212949329 : Int) * (12443887290536024740209 : Int) * (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 : Int) = (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761 : Int) * 82741389130639077934392949974657773924178412341757810231698710619994904401 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP3 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761) (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761 : Int) * 360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 = (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761 : Int) * 360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP3 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 3 q11EdgeS003G003082P02LogP3 q11EdgeS003G003082P02LogP4 q11EdgeS003G003082P02LogP3_exact hBridge19
theorem q11EdgeS003G003082P02LogP5_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P02LogP5 := by
  have hBridge1 : q11EdgeS003G003082P02LogP5 = N3.frac (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049) (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP4 = N3.frac (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761) (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23978624979704467490571564434750156073868114990060972821781232631916733078717829905869761 : Int) * (12443887290536024740209 : Int) * (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 : Int) = (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049 : Int) * 360548542167748435797394703342697105408166929261555830437888420344140237808955217009643382212619201 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP4 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049) (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049 : Int) * 1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 = (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049 : Int) * 1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP4 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 4 q11EdgeS003G003082P02LogP4 q11EdgeS003G003082P02LogP5 q11EdgeS003G003082P02LogP4_exact hBridge19
theorem q11EdgeS003G003082P02LogP6_exact : (q11EdgeS003G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P02LogP6 := by
  have hBridge1 : q11EdgeS003G003082P02LogP6 = N3.frac (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241) (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801) := rfl
  have hBridge2 : q11EdgeS003G003082P02LogP5 = N3.frac (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049) (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001) := rfl
  have hBridge3 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hInt4 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge8 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge10 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge9.trans hBridge8
  have hInt11 : (1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298387306629474067187456810589233810476183393602395575773274887482706977974734333232274336825347779564213920049 : Int) * (12443887290536024740209 : Int) * (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 : Int) = (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241 : Int) * 1571103079427893267429397003204137024948843888701997330490221963362328112846787883173665604079368492354283098867225193374001 * 4357535520687041080594801 := rfl
  have hBridge15 : (q11EdgeS003G003082P02LogP5 * (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241) (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241 : Int) * 6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 = (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241 : Int) * 6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 := rfl
  have hBridge19 : (q11EdgeS003G003082P02LogP5 * (q11EdgeS003G003082P02LogY ^ 2)) = q11EdgeS003G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02LogY ^ 2) 5 q11EdgeS003G003082P02LogP5 q11EdgeS003G003082P02LogP6 q11EdgeS003G003082P02LogP5_exact hBridge19
def q11EdgeS003G003082P02LogPositive : QI := ⟨((703310658353 : Rat) / 549755813888), ((351655329177 : Rat) / 274877906944)⟩
theorem q11EdgeS003G003082P02LogPositive_exact : logPos q11EdgeS003G003082P02LogArgument q11EdgeS003G003082P02LogK = q11EdgeS003G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P02LogArgument q11EdgeS003G003082P02LogK q11EdgeS003G003082P02LogDown q11EdgeS003G003082P02LogUp q11EdgeS003G003082P02LogY q11EdgeS003G003082P02LogH0 q11EdgeS003G003082P02LogP6 q11EdgeS003G003082P02LogPositive
    q11EdgeS003G003082P02LogDown_exact q11EdgeS003G003082P02LogUp_exact q11EdgeS003G003082P02LogY_exact q11EdgeS003G003082P02LogH0_exact q11EdgeS003G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02LogDown = N3.frac (987959454823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P02LogUp = N3.frac (123494931853) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G003082P02LogY = N3.frac (-111552172953) (2087471082599) := rfl
  have hBridge7 : q11EdgeS003G003082P02LogH0 = N3.frac (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036) (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055) := rfl
  have hBridge8 : q11EdgeS003G003082P02LogP6 = N3.frac (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241) (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (987959454823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987959454822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2087471082599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087471082598 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111552172953 : Int) * 1 < (0 : Int) * 2087471082599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111552172952 rfl
  have hBridge16 : q11EdgeS003G003082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082P02LogY) = N3.frac (111552172953) (2087471082599) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111552172953) (2087471082599))
  have hInt18 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111552172953 : Int) * (86493065393899410949002815595022320387645375376850224464822473211021680052583712571094933885708094605489886504485914704350036 : Int) * (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) = (-9648489390055406161267983948139895489777994918469003791876748396077099719058448439241622373400609704303694122640753367452061077323776308 : Int) * 2087471082599 * 86410669368534129708616835176227536372186413878609853176962207984928046206573333574551608224365267079485570437697385635570055 := rfl
  have hBridge22 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0) = N3.frac (-9648489390055406161267983948139895489777994918469003791876748396077099719058448439241622373400609704303694122640753367452061077323776308) (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9648489390055406161267983948139895489777994918469003791876748396077099719058448439241622373400609704303694122640753367452061077323776308 : Int) * (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) = (-19296978780110812322535967896279790979555989836938007583753496792154199438116896878483244746801219408607388245281506734904122154647552616 : Int) * 1 * 180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) = N3.frac (-19296978780110812322535967896279790979555989836938007583753496792154199438116896878483244746801219408607388245281506734904122154647552616) (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14291114007118939523385343024962698477692021665348829295485448069077759937512134782258797149516081499627164131673402951204960878008375040447392668966656484793799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111552172953 : Int) * (3713098012623788062576326913001763173222349152830772965054851375166158103862168224284701693750746870599868143885810042937566721550241 : Int) * (14291114007118939523385343024962698477692021665348829295485448069077759937512134782258797149516081499627164131673402951204960878008375040447392668966656484793799 : Int) = (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 2087471082599 * 6846137475267838549008415788969792981352119956945544619178138555976439122945535370829353344014036428487758237126676405458383116963726903205129168801 := rfl
  have hBridge32 : ((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) = N3.frac (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673) (14291114007118939523385343024962698477692021665348829295485448069077759937512134782258797149516081499627164131673402951204960878008375040447392668966656484793799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2087471082599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111552172953 : Int) * (-111552172953 : Int) * (4357535520687041080594801 : Int) = (12443887290536024740209 : Int) * 2087471082599 * 2087471082599 := rfl
  have hBridge37 : (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) = N3.frac (12443887290536024740209) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082P02LogY ^ 2) = (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogY) := pow_two q11EdgeS003G003082P02LogY
  have hBridge39 : (q11EdgeS003G003082P02LogY ^ 2) = N3.frac (12443887290536024740209) (4357535520687041080594801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4357535520687041080594801 - (12443887290536024740209 : Int) * 1) * (4357535520687041080594801 : Int) = (4345091633396505055854592 : Int) * 1 * 4357535520687041080594801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2)) = N3.frac (4345091633396505055854592) (4357535520687041080594801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14291114007118939523385343024962698477692021665348829295485448069077759937512134782258797149516081499627164131673402951204960878008375040447392668966656484793799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4357535520687041080594801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14250302633094213354035427961459211535675630483873506959074526814010482645229749490719049811539692787838870453376490786288192608235117050582948882352410992836608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4345091633396505055854592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 4357535520687041080594801 * (14250302633094213354035427961459211535675630483873506959074526814010482645229749490719049811539692787838870453376490786288192608235117050582948882352410992836608 : Int) = (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 14291114007118939523385343024962698477692021665348829295485448069077759937512134782258797149516081499627164131673402951204960878008375040447392668966656484793799 * (4345091633396505055854592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))) = N3.frac (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673) (14250302633094213354035427961459211535675630483873506959074526814010482645229749490719049811539692787838870453376490786288192608235117050582948882352410992836608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14250302633094213354035427961459211535675630483873506959074526814010482645229749490719049811539692787838870453376490786288192608235117050582948882352410992836608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * (7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 : Int) = (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 1 * 14250302633094213354035427961459211535675630483873506959074526814010482645229749490719049811539692787838870453376490786288192608235117050582948882352410992836608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2)))) = N3.frac (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673) (7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G003082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G003082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((123494931853 : Int) * 1099511627776 - (987959454823 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987959454823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (987959454823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (987959454823 : Int) = (1 : Int) * 1099511627776 * (987959454823 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) / q11EdgeS003G003082P02LogDown) = N3.frac (1) (987959454823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19296978780110812322535967896279790979555989836938007583753496792154199438116896878483244746801219408607388245281506734904122154647552616 : Int) * 7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 - (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945) * (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) = (-3811233683967701483953351463854925148419256276373043186706733464084198290259097882585494817396939889422544926335430650850344441683341312013508782385064970758941 : Int) * 180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 * 7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) = N3.frac (-3811233683967701483953351463854925148419256276373043186706733464084198290259097882585494817396939889422544926335430650850344441683341312013508782385064970758941) (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3811233683967701483953351463854925148419256276373043186706733464084198290259097882585494817396939889422544926335430650850344441683341312013508782385064970758941 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) * (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Int) = (4346518686037863960767344159815405467392193395382449547524759893911742949849169087670291568423728014283738698549132150362612100162572636189790485660359479850302667706149405043 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogK : Rat) * L2.lo)) = N3.frac (4346518686037863960767344159815405467392193395382449547524759893911742949849169087670291568423728014283738698549132150362612100162572636189790485660359479850302667706149405043) (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19296978780110812322535967896279790979555989836938007583753496792154199438116896878483244746801219408607388245281506734904122154647552616 : Int) * 7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 + (414204151695649383278531206562641269893245591021531415338475405734245157914575127028987938053295354182080002045744971392275799103349676310831673 : Int) * 180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945) * (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) = (-3811233683967697341911834507361092363107190649960344254250823248770044905505040540133915671645669599543164393381888830050323984233627389255517748888301862442211 : Int) * 180379773534838187448526673344196840299602622371821188780461739828407150889953531826953600096112276160027518705579231873435414393355972945 * 7125151316547106677017713980729605767837815241936753479537263407005241322614874745359524905769846393919435226688245393144096304117558525291474441176205496418304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) = N3.frac (-3811233683967697341911834507361092363107190649960344254250823248770044905505040540133915671645669599543164393381888830050323984233627389255517748888301862442211) (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987959454823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3811233683967697341911834507361092363107190649960344254250823248770044905505040540133915671645669599543164393381888830050323984233627389255517748888301862442211 : Int) * 987959454823 + (1 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) * (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) = (-3811233683931637404017806110829038731321439359523767527914459730735569837166200366061135443495841603908091709961894594458155673373609077529546126093362013983971 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 * 987959454823 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) / q11EdgeS003G003082P02LogDown)) = N3.frac (-3811233683931637404017806110829038731321439359523767527914459730735569837166200366061135443495841603908091709961894594458155673373609077529546126093362013983971) (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3811233683931637404017806110829038731321439359523767527914459730735569837166200366061135443495841603908091709961894594458155673373609077529546126093362013983971 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520) * (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Int) = (4346518686041303299452074390737280227435146319791988933937442607016753553552502956707386808742717485048666416275957341892017991636019929320226774430355983873652882131404422797 : Int) * 35625756582735533385088569903648028839189076209683767397686317035026206613074373726797624528849231969597176133441226965720481520587792626457372205881027482091520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) / q11EdgeS003G003082P02LogDown)) + ((q11EdgeS003G003082P02LogK : Rat) * L2.hi)) = N3.frac (4346518686041303299452074390737280227435146319791988933937442607016753553552502956707386808742717485048666416275957341892017991636019929320226774430355983873652882131404422797) (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1406621316706 : Int) * 3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 ≤ (4346518686037863960767344159815405467392193395382449547524759893911742949849169087670291568423728014283738698549132150362612100162572636189790485660359479850302667706149405043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2917613596157106858298958697042638996413699198304448069328198450102418025004992479999331710831613411703136959972034946256784000482271559567206975798216063863560383882873274368 rfl
  have hInt115 : (4346518686037863960767344159815405467392193395382449547524759893911742949849169087670291568423728014283738698549132150362612100162572636189790485660359479850302667706149405043 : Int) * 1099511627776 < ((1406621316706 : Int)+1) * 3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479923309392470223866622996954556136718193598181812096619364438522365167922785165760024266117051441354455063251959019437689411133843307305329893811714688136439616117126725631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogK : Rat) * L2.lo))) = N3.frac (1406621316706) 1099511627776 := root129_rdn_cert (1406621316706 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1406621316708 : Int)-1) * 3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 < (4346518686041303299452074390737280227435146319791988933937442607016753553552502956707386808742717485048666416275957341892017991636019929320226774430355983873652882131404422797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3301669566328232852480263503482017458553940818811215080486851661070710975045808244113994218033387327447761775848079684736742940853183247253915114731412687494341238495192809471 rfl
  have hInt119 : (4346518686041303299452074390737280227435146319791988933937442607016753553552502956707386808742717485048666416275957341892017991636019929320226774430355983873652882131404422797 : Int) * 1099511627776 ≤ (1406621316708 : Int) * 3397536905549577082165581693997195133131892796486260165947562888624783192927777645759355976948664853057592023223993965694473411616114866872536869609930752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95867339221344229685318190515177674577951977675045085460711227554072217881969401645361758915277525609830247375914280957730470762931619618621754878518064505658761504807190528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) / q11EdgeS003G003082P02LogDown)) + ((q11EdgeS003G003082P02LogK : Rat) * L2.hi))) = N3.frac (1406621316708) 1099511627776 := root129_rup_cert (1406621316708 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082P02LogPositive.lo = N3.frac (703310658353) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G003082P02LogPositive.hi = N3.frac (351655329177) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1406621316706 : Int) * 549755813888 = (703310658353 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogK : Rat) * L2.lo))) = q11EdgeS003G003082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1406621316708 : Int) * 274877906944 = (351655329177 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082P02LogY * q11EdgeS003G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082P02LogY) * q11EdgeS003G003082P02LogP6) / ((1 : Rat) - (q11EdgeS003G003082P02LogY ^ 2))))) + ((q11EdgeS003G003082P02LogUp - q11EdgeS003G003082P02LogDown) / q11EdgeS003G003082P02LogDown)) + ((q11EdgeS003G003082P02LogK : Rat) * L2.hi))) = q11EdgeS003G003082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082P02LogValue : QI := ⟨((703310658353 : Rat) / 549755813888), ((351655329177 : Rat) / 274877906944)⟩
theorem q11EdgeS003G003082P02LogValue_exact : logI q11EdgeS003G003082P02LogArgument = q11EdgeS003G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P02LogArgument q11EdgeS003G003082P02LogK q11EdgeS003G003082P02LogPositive q11EdgeS003G003082P02LogValue q11EdgeS003G003082P02LogK_exact q11EdgeS003G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02LogArgument = N3.frac (357358759696976720096166200912001109815961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (357358759696976720096166200912001109815961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357358759696976720096166200912001109815960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P02LogPositive.lo = N3.frac (703310658353) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G003082P02LogPositive.hi = N3.frac (351655329177) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G003082P02LogValue.lo = N3.frac (703310658353) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G003082P02LogValue.hi = N3.frac (351655329177) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (703310658353 : Int) * 549755813888 = (703310658353 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G003082P02LogPositive.lo = q11EdgeS003G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351655329177 : Int) * 274877906944 = (351655329177 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G003082P02LogPositive.hi = q11EdgeS003G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P02AtanMagnitude : Rat := ((593915938008099942469 : Rat) / 67989839512500000000)
def q11EdgeS003G003082P02AtanReduced : Rat := ((67989839512500000000 : Rat) / 593915938008099942469)
def q11EdgeS003G003082P02AtanRatio : Rat := ((67989839512500000000 : Rat) / 593915938008099942469)
def q11EdgeS003G003082P02AtanDown : Rat := ((62934511713 : Rat) / 549755813888)
def q11EdgeS003G003082P02AtanUp : Rat := ((125869023427 : Rat) / 1099511627776)
def q11EdgeS003G003082P02AtanIndex : Nat := 0
theorem q11EdgeS003G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P02AtanArgument = q11EdgeS003G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P02AtanArgument = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (593915938008099942469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593915938008099942469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P02AtanMagnitude = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (593915938008099942469 : Int) * 67989839512500000000 = (593915938008099942469 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082P02AtanArgument = q11EdgeS003G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P02AtanMagnitude = q11EdgeS003G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P02AtanMagnitude = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (593915938008099942469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525926098495599942468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (593915938008099942469 : Int) = (67989839512500000000 : Int) * 1 * (593915938008099942469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P02AtanMagnitude) = N3.frac (67989839512500000000) (593915938008099942469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P02AtanReduced = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hInt14 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 593915938008099942469 = (67989839512500000000 : Int) * 593915938008099942469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P02AtanMagnitude) = q11EdgeS003G003082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P02AtanIndex_exact : atIdx q11EdgeS003G003082P02AtanReduced = q11EdgeS003G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P02AtanReduced = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (593915938008099942469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593915938008099942468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (67989839512500000000 : Int) * 8 < (1 : Int) * 593915938008099942469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49997221908099942468 rfl
  have hBridge13 : q11EdgeS003G003082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082P02AtanIndex]
theorem q11EdgeS003G003082P02AtanRatio_exact : (q11EdgeS003G003082P02AtanReduced - (q11EdgeS003G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P02AtanReduced * ((q11EdgeS003G003082P02AtanIndex : Rat) / 4)) = q11EdgeS003G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P02AtanReduced = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 1 - (0 : Int) * 593915938008099942469) * (593915938008099942469 : Int) = (67989839512500000000 : Int) * 593915938008099942469 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082P02AtanReduced - ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (67989839512500000000) (593915938008099942469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 593915938008099942469 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082P02AtanReduced * ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P02AtanReduced * ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (67989839512500000000 : Int) * 1 * (593915938008099942469 : Int) = (67989839512500000000 : Int) * 593915938008099942469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P02AtanReduced - ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P02AtanReduced * ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (67989839512500000000) (593915938008099942469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P02AtanRatio = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hInt35 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (593915938008099942469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (67989839512500000000 : Int) * 593915938008099942469 = (67989839512500000000 : Int) * 593915938008099942469 := rfl
  have hBridge38 : ((q11EdgeS003G003082P02AtanReduced - ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P02AtanReduced * ((q11EdgeS003G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P02AtanDown_exact : rdn q11EdgeS003G003082P02AtanRatio = q11EdgeS003G003082P02AtanDown := by
  have hBridge1 : q11EdgeS003G003082P02AtanRatio = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hInt2 : 0 < (593915938008099942469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125869023426 : Int) * 593915938008099942469 ≤ (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401581862820186721206 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 < ((125869023426 : Int)+1) * 593915938008099942469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192334075187913221262 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P02AtanRatio) = N3.frac (125869023426) 1099511627776 := root129_rdn_cert (125869023426 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125869023426 : Int) * 549755813888 = (62934511713 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P02AtanRatio) = q11EdgeS003G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P02AtanUp_exact : rup q11EdgeS003G003082P02AtanRatio = q11EdgeS003G003082P02AtanUp := by
  have hBridge1 : q11EdgeS003G003082P02AtanRatio = N3.frac (67989839512500000000) (593915938008099942469) := rfl
  have hInt2 : 0 < (593915938008099942469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125869023427 : Int)-1) * 593915938008099942469 < (67989839512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401581862820186721205 rfl
  have hInt4 : (67989839512500000000 : Int) * 1099511627776 ≤ (125869023427 : Int) * 593915938008099942469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192334075187913221263 rfl
  have hBridge5 : (rup q11EdgeS003G003082P02AtanRatio) = N3.frac (125869023427) 1099511627776 := root129_rup_cert (125869023427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P02AtanUp = N3.frac (125869023427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125869023427 : Int) * 1099511627776 = (125869023427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P02AtanRatio) = q11EdgeS003G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P02AtanH0 : Rat := ((966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G003082P02AtanH1 : Rat := ((3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G003082P02AtanH2 : Rat := ((2106040048441992417426030173408178730470149689964545958660744501448670493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G003082P02AtanH3 : Rat := ((994650640443124045929604317986322202122504123015 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G003082P02AtanH4 : Rat := ((3288899229059246622692663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P02AtanP1 : Rat := ((3960752764553734194369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G003082P02AtanP2 : Rat := ((15687562461920048178043281529845485471308161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G003082P02AtanP3 : Rat := ((62134556390159215329662755549724117846147689103013522795869945409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G003082P02AtanP4 : Rat := ((246099615996643003042212944171638139889382254482719297258767167358709521137552625201921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G003082P02AtanP5 : Rat := ((974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G003082P02AtanP6 : Rat := ((3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G003082P02AtanH6_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 6 0 = q11EdgeS003G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P02AtanH5_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 5 1 = q11EdgeS003G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3960752764553734194369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH6)) = q11EdgeS003G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 5 0 q11EdgeS003G003082P02AtanH6 q11EdgeS003G003082P02AtanH5 q11EdgeS003G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a5ba23de0755095 : q11EdgeS003G003082P02AtanH4 = N3.frac (3288899229059246622692663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanH4_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 4 2 = q11EdgeS003G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH4 = N3.frac (3288899229059246622692663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a5ba23de0755095
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3960752764553734194369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3960752764553734194369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH5) = N3.frac (-3960752764553734194369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3960752764553734194369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288899229059246622692663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH5)) = N3.frac (3288899229059246622692663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288899229059246622692663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288899229059246622692663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH5)) = q11EdgeS003G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 4 1 q11EdgeS003G003082P02AtanH5 q11EdgeS003G003082P02AtanH4 q11EdgeS003G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_57eac662338e5f30 : q11EdgeS003G003082P02AtanH3 = N3.frac (994650640443124045929604317986322202122504123015) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanH3_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 3 3 = q11EdgeS003G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH3 = N3.frac (994650640443124045929604317986322202122504123015) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57eac662338e5f30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH4 = N3.frac (3288899229059246622692663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2a5ba23de0755095
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3960752764553734194369 : Int) * (3288899229059246622692663 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1447390745981672905061286358017481984421357183 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH4) = N3.frac (-1447390745981672905061286358017481984421357183) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1447390745981672905061286358017481984421357183 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (994650640443124045929604317986322202122504123015 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH4)) = N3.frac (994650640443124045929604317986322202122504123015) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (994650640443124045929604317986322202122504123015 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (994650640443124045929604317986322202122504123015 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH4)) = q11EdgeS003G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 3 2 q11EdgeS003G003082P02AtanH4 q11EdgeS003G003082P02AtanH3 q11EdgeS003G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b7f2291ad5d8f85 : q11EdgeS003G003082P02AtanH2 = N3.frac (2106040048441992417426030173408178730470149689964545958660744501448670493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanH2_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 2 4 = q11EdgeS003G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH2 = N3.frac (2106040048441992417426030173408178730470149689964545958660744501448670493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b7f2291ad5d8f85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH3 = N3.frac (994650640443124045929604317986322202122504123015) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_57eac662338e5f30
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3960752764553734194369 : Int) * (994650640443124045929604317986322202122504123015 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3939565273900245820774926434629021776958374692786620065862591896302535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH3) = N3.frac (-3939565273900245820774926434629021776958374692786620065862591896302535) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3939565273900245820774926434629021776958374692786620065862591896302535 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2106040048441992417426030173408178730470149689964545958660744501448670493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH3)) = N3.frac (2106040048441992417426030173408178730470149689964545958660744501448670493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2106040048441992417426030173408178730470149689964545958660744501448670493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2106040048441992417426030173408178730470149689964545958660744501448670493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH3)) = q11EdgeS003G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 2 3 q11EdgeS003G003082P02AtanH3 q11EdgeS003G003082P02AtanH2 q11EdgeS003G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45645237f1804642 : q11EdgeS003G003082P02AtanH1 = N3.frac (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanH1_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 1 5 = q11EdgeS003G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH1 = N3.frac (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_45645237f1804642
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH2 = N3.frac (2106040048441992417426030173408178730470149689964545958660744501448670493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2b7f2291ad5d8f85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3960752764553734194369 : Int) * (2106040048441992417426030173408178730470149689964545958660744501448670493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-8341503944127501750520067179766452781637719620333267998945926503002505793970418760847497053917 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH2) = N3.frac (-8341503944127501750520067179766452781637719620333267998945926503002505793970418760847497053917) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-8341503944127501750520067179766452781637719620333267998945926503002505793970418760847497053917 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH2)) = N3.frac (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH2)) = q11EdgeS003G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 1 4 q11EdgeS003G003082P02AtanH2 q11EdgeS003G003082P02AtanH1 q11EdgeS003G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e3e86aa9f5c54a5d : q11EdgeS003G003082P02AtanH0 = N3.frac (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanH0_exact : hsum (-q11EdgeS003G003082P02AtanDown ^ 2) 0 6 = q11EdgeS003G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge8 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (-3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P02AtanH0 = N3.frac (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3e86aa9f5c54a5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P02AtanH1 = N3.frac (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_45645237f1804642
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3960752764553734194369 : Int) * (3187299741408048673350327911254753626506810439214435025806330263504877617092880195900427834895209 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4208035420747776963113317425546198400122166213079319106470346048041385454154858590078782498322164333601932500384292707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH1) = N3.frac (-4208035420747776963113317425546198400122166213079319106470346048041385454154858590078782498322164333601932500384292707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4208035420747776963113317425546198400122166213079319106470346048041385454154858590078782498322164333601932500384292707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH1)) = N3.frac (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P02AtanDown ^ 2)) * q11EdgeS003G003082P02AtanH1)) = q11EdgeS003G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P02AtanDown ^ 2) 0 5 q11EdgeS003G003082P02AtanH1 q11EdgeS003G003082P02AtanH0 q11EdgeS003G003082P02AtanH1_exact hBridge33
theorem q11EdgeS003G003082P02AtanP0_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9b6de5d225be07a : q11EdgeS003G003082P02AtanP1 = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP1_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP1 = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b6de5d225be07a
  have hBridge2 : q11EdgeS003G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP0 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3960752764553734194369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3960752764553734194369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP0 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 0 q11EdgeS003G003082P02AtanP0 q11EdgeS003G003082P02AtanP1 q11EdgeS003G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_858c32376bf8550e : q11EdgeS003G003082P02AtanP2 = N3.frac (15687562461920048178043281529845485471308161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP2_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP2 = N3.frac (15687562461920048178043281529845485471308161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_858c32376bf8550e
  have hBridge2 : q11EdgeS003G003082P02AtanP1 = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9b6de5d225be07a
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3960752764553734194369 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15687562461920048178043281529845485471308161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP1 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (15687562461920048178043281529845485471308161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15687562461920048178043281529845485471308161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15687562461920048178043281529845485471308161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP1 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 1 q11EdgeS003G003082P02AtanP1 q11EdgeS003G003082P02AtanP2 q11EdgeS003G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6c7e792be9c68516 : q11EdgeS003G003082P02AtanP3 = N3.frac (62134556390159215329662755549724117846147689103013522795869945409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP3_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP3 = N3.frac (62134556390159215329662755549724117846147689103013522795869945409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c7e792be9c68516
  have hBridge2 : q11EdgeS003G003082P02AtanP2 = N3.frac (15687562461920048178043281529845485471308161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_858c32376bf8550e
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15687562461920048178043281529845485471308161 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (62134556390159215329662755549724117846147689103013522795869945409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP2 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (62134556390159215329662755549724117846147689103013522795869945409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62134556390159215329662755549724117846147689103013522795869945409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (62134556390159215329662755549724117846147689103013522795869945409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP2 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 2 q11EdgeS003G003082P02AtanP2 q11EdgeS003G003082P02AtanP3 q11EdgeS003G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e12f3c1564b8d15 : q11EdgeS003G003082P02AtanP4 = N3.frac (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP4_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP4 = N3.frac (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e12f3c1564b8d15
  have hBridge2 : q11EdgeS003G003082P02AtanP3 = N3.frac (62134556390159215329662755549724117846147689103013522795869945409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c7e792be9c68516
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62134556390159215329662755549724117846147689103013522795869945409 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP3 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP3 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 3 q11EdgeS003G003082P02AtanP3 q11EdgeS003G003082P02AtanP4 q11EdgeS003G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c42328f40ec209c : q11EdgeS003G003082P02AtanP5 = N3.frac (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP5_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP5 = N3.frac (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c42328f40ec209c
  have hBridge2 : q11EdgeS003G003082P02AtanP4 = N3.frac (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e12f3c1564b8d15
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246099615996643003042212944171638139889382254482719297258767167358709521137552625201921 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP4 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP4 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 4 q11EdgeS003G003082P02AtanP4 q11EdgeS003G003082P02AtanP5 q11EdgeS003G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df8c73ad95af25b6 : q11EdgeS003G003082P02AtanP6 = N3.frac (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanP6_exact : (q11EdgeS003G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P02AtanP6 = N3.frac (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df8c73ad95af25b6
  have hBridge2 : q11EdgeS003G003082P02AtanP5 = N3.frac (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c42328f40ec209c
  have hBridge3 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62934511713 : Int) * (62934511713 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3960752764553734194369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P02AtanDown ^ 2) = (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanDown) := pow_two q11EdgeS003G003082P02AtanDown
  have hBridge10 : (q11EdgeS003G003082P02AtanDown ^ 2) = N3.frac (3960752764553734194369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (974739734414316161619126705602474053714515038145622652316873190248412582858201194786557138208170730886182849 : Int) * (3960752764553734194369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P02AtanP5 * (q11EdgeS003G003082P02AtanDown ^ 2)) = N3.frac (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P02AtanP5 * (q11EdgeS003G003082P02AtanDown ^ 2)) = q11EdgeS003G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P02AtanDown ^ 2) 5 q11EdgeS003G003082P02AtanP5 q11EdgeS003G003082P02AtanP6 q11EdgeS003G003082P02AtanP5_exact hBridge19
def q11EdgeS003G003082P02AtanSeries : QI := ⟨((239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Rat) / (5005 * 2 ^ 507)), ((239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G003082P02AtanShifted : QI := ⟨((239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Rat) / (5005 * 2 ^ 507)), ((239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G003082P02AtanPositive : QI := ⟨((58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G003082P02AtanValue : QI := ⟨((800892679297 : Rat) / 549755813888), ((400446339649 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_122d54d9bf843bcf : q11EdgeS003G003082P02AtanSeries.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c80b2cbb26437f03 : q11EdgeS003G003082P02AtanSeries.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanSeries_exact : atser q11EdgeS003G003082P02AtanRatio = q11EdgeS003G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P02AtanRatio q11EdgeS003G003082P02AtanDown q11EdgeS003G003082P02AtanUp q11EdgeS003G003082P02AtanH0 q11EdgeS003G003082P02AtanP6 q11EdgeS003G003082P02AtanSeries
    q11EdgeS003G003082P02AtanDown_exact q11EdgeS003G003082P02AtanUp_exact q11EdgeS003G003082P02AtanH0_exact q11EdgeS003G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02AtanDown = N3.frac (62934511713) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G003082P02AtanUp = N3.frac (125869023427) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082P02AtanH0 = N3.frac (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3e86aa9f5c54a5d
  have hBridge7 : q11EdgeS003G003082P02AtanP6 = N3.frac (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df8c73ad95af25b6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (62934511713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62934511713 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (62934511713 : Int) * (966657397258412190827442230641992445757042609411189286791775603432573198995536410875168738022042157055873381180775653533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (60836111290217636111411654226169321087154115254228576202857117906294920997914466084941287523899640585412648903366439137697818332029 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) = N3.frac (60836111290217636111411654226169321087154115254228576202857117906294920997914466084941287523899640585412648903366439137697818332029) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62934511713 : Int) * (3860703097801875379858191198295436918436168913161672971234168155198458751475339010869067073161589689578236496466611001324640177281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) = N3.frac (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat)) = N3.frac (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((60836111290217636111411654226169321087154115254228576202857117906294920997914466084941287523899640585412648903366439137697818332029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) - ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat))) = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((60836111290217636111411654226169321087154115254228576202857117906294920997914466084941287523899640585412648903366439137697818332029 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (242971464329027510647051658248117680377773698108219787470812267829149004134272079010185136025270694260461558816762013176280225752601490992353 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (239025623537096285735100191411106228335554202437458538308021983134646307751717688339371370872290301271836943843546699310708736920298917165795295434608016993 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) + ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat))) = N3.frac (239025623537096285735100191411106228335554202437458538308021983134646307751717688339371370872290301271836943843546699310708736920298917165795295434608016993) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((125869023427 : Int) * 549755813888 - (62934511713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G003082P02AtanUp - q11EdgeS003G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((239025623537096285735100191411106228335554202437458538308021983134646307751717688339371370872290301271836943843546699310708736920298917165795295434608016993 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) + ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P02AtanUp - q11EdgeS003G003082P02AtanDown)) = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082P02AtanSeries.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_122d54d9bf843bcf
  have hBridge52 : q11EdgeS003G003082P02AtanSeries.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80b2cbb26437f03
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) - ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat))) = q11EdgeS003G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanH0) + ((q11EdgeS003G003082P02AtanDown * q11EdgeS003G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P02AtanUp - q11EdgeS003G003082P02AtanDown)) = q11EdgeS003G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a612dbcc7deabbd8 : q11EdgeS003G003082P02AtanShifted.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_521711fa4c20305f : q11EdgeS003G003082P02AtanShifted.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanShifted_exact : atanS q11EdgeS003G003082P02AtanReduced = q11EdgeS003G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P02AtanReduced q11EdgeS003G003082P02AtanRatio q11EdgeS003G003082P02AtanIndex q11EdgeS003G003082P02AtanSeries q11EdgeS003G003082P02AtanShifted
    q11EdgeS003G003082P02AtanIndex_exact q11EdgeS003G003082P02AtanRatio_exact q11EdgeS003G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02AtanSeries.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_122d54d9bf843bcf
  have hBridge5 : q11EdgeS003G003082P02AtanSeries.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c80b2cbb26437f03
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082P02AtanSeries.lo) = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082P02AtanSeries.hi) = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082P02AtanShifted.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a612dbcc7deabbd8
  have hBridge17 : q11EdgeS003G003082P02AtanShifted.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_521711fa4c20305f
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082P02AtanSeries.lo) = q11EdgeS003G003082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082P02AtanSeries.hi) = q11EdgeS003G003082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8f9e9a9be486de06 : q11EdgeS003G003082P02AtanPositive.lo = N3.frac (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e23b5f6744d61e88 : q11EdgeS003G003082P02AtanPositive.hi = N3.frac (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P02AtanPositive_exact : atanP q11EdgeS003G003082P02AtanMagnitude = q11EdgeS003G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P02AtanMagnitude q11EdgeS003G003082P02AtanReduced q11EdgeS003G003082P02AtanShifted q11EdgeS003G003082P02AtanPositive
    q11EdgeS003G003082P02AtanReduced_exact q11EdgeS003G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02AtanMagnitude = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (593915938008099942469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525926098495599942468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P02AtanShifted.lo = N3.frac (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a612dbcc7deabbd8
  have hBridge24 : q11EdgeS003G003082P02AtanShifted.hi = N3.frac (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_521711fa4c20305f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (239025623539003555204623084613995009357907082974601083926190706353646561729125523489858788710266635750088015293211608220652906860190484196834704354036481633 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P02AtanShifted.hi) = N3.frac (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (239025623536909197707566840227907998558703151823567652560478653898293782305489243606187981371452458717097485408966143910419830170153181391965792286543905183 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P02AtanShifted.lo) = N3.frac (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P02AtanPositive.lo = N3.frac (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9e9a9be486de06
  have hBridge46 : q11EdgeS003G003082P02AtanPositive.hi = N3.frac (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23b5f6744d61e88
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P02AtanShifted.hi) = q11EdgeS003G003082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P02AtanShifted.lo) = q11EdgeS003G003082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P02AtanValue_exact : atanI q11EdgeS003G003082P02AtanArgument = q11EdgeS003G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P02AtanArgument q11EdgeS003G003082P02AtanMagnitude q11EdgeS003G003082P02AtanPositive q11EdgeS003G003082P02AtanValue
    q11EdgeS003G003082P02AtanMagnitude_exact q11EdgeS003G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02AtanArgument = N3.frac (593915938008099942469) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (593915938008099942469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593915938008099942469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P02AtanPositive.lo = N3.frac (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f9e9a9be486de06
  have hBridge10 : q11EdgeS003G003082P02AtanPositive.hi = N3.frac (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e23b5f6744d61e88
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1601785358594 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5506855022596393161309263668924810188684105642538652534658137245758747458859883435715063724050643236069519385113706129149449416015363387178348834043571749133473697234944 rfl
  have hInt13 : (58270193313129009826498650618959543314294836796784838016850460944616807093714159655953060817005276336992378657952091401119692556692213957785670998777386970110280137077219 : Int) * 1099511627776 < ((1601785358594 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34491484802892352100936865316969071053611532639799089827070069046529215556290009501762394313281266692007111117958652648685346406768221554794085933009228250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P02AtanPositive.lo) = N3.frac (1601785358594) 1099511627776 := root129_rdn_cert (1601785358594 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1601785358596 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9430375553665816816078293789052401555084281450433084015600210565570954274341319270919614279210120995712040878413275264457664956241356766474754474299143023354471207927807 rfl
  have hInt17 : (58270193313168956525784950690319176425051332852157297370680653515441199880833246089248431741296078921968434196968506053112848930987156875119762886893467378989148658568733 : Int) * 1099511627776 ≤ (1601785358596 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30567964271822928446167835196841479687211356831904658346127995726717008740808573666557843758121788932364589624659083513377130866542228175497680292753656976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G003082P02AtanPositive.hi) = N3.frac (1601785358596) 1099511627776 := root129_rup_cert (1601785358596 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P02AtanValue.lo = N3.frac (800892679297) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G003082P02AtanValue.hi = N3.frac (400446339649) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601785358594 : Int) * 549755813888 = (800892679297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P02AtanPositive.lo) = q11EdgeS003G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601785358596 : Int) * 274877906944 = (400446339649 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P02AtanPositive.hi) = q11EdgeS003G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P02 : EV := ⟨⟨((-50109663951 : Rat) / 137438953472), ((-400877311605 : Rat) / 1099511627776)⟩, ⟨((703310658353 : Rat) / 1099511627776), ((351655329177 : Rat) / 549755813888)⟩, ⟨((800892679297 : Rat) / 549755813888), ((400446339649 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G003082P02AtU_exact : edge q11EdgeS003G003082P02U q11EdgeS003G003082Y = q11EdgeS003G003082P02 := by
  refine q11Edge082_exact q11EdgeS003G003082P02U q11EdgeS003G003082Y q11EdgeS003G003082P02LogArgument q11EdgeS003G003082P02AtanArgument q11EdgeS003G003082P02LogValue q11EdgeS003G003082P02AtanValue q11EdgeS003G003082P02
    q11EdgeS003G003082P02LogArgument_exact q11EdgeS003G003082P02AtanArgument_exact q11EdgeS003G003082P02LogValue_exact q11EdgeS003G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P02U = N3.frac (593915938008099942469) (315320765905721405000) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (315320765905721405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315320765905721404999 rfl
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (593915938008099942469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593915938008099942469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P02LogValue.lo = N3.frac (703310658353) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G003082P02LogValue.hi = N3.frac (351655329177) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (703310658353 : Int) * (1099511627776 : Int) = (703310658353 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) = N3.frac (703310658353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (351655329177 : Int) * (549755813888 : Int) = (351655329177 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) = N3.frac (351655329177) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P02AtanValue.lo = N3.frac (800892679297) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G003082P02AtanValue.hi = N3.frac (400446339649) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((703310658353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-396200969423 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-396200969423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (593915938008099942469 : Int) * (-396200969423 : Int) * (346698848592574784963115745280000 : Int) = (-235310070394579568832488328125387 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-235310070394579568832488328125387) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (800892679297 : Int) * (1083433901851796203009736704 : Int) = (340328529575869758266953125 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.lo) = N3.frac (340328529575869758266953125) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-235310070394579568832488328125387 : Int) * 1083433901851796203009736704 + (340328529575869758266953125 : Int) * 346698848592574784963115745280000) * (346698848592574784963115745280000 : Int) = (-126404940930301246187063328125387 : Int) * 346698848592574784963115745280000 * 1083433901851796203009736704 := rfl
  have hBridge57 : ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.lo)) = N3.frac (-126404940930301246187063328125387) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((351655329177 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-198100484711 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-198100484711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (593915938008099942469 : Int) * (-198100484711 : Int) * (173349424296287392481557872640000 : Int) = (-117655035196992826447240114091459 : Int) * 315320765905721405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-117655035196992826447240114091459) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (400446339649 : Int) * (541716950925898101504868352 : Int) = (170164264788147347381953125 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.hi) = N3.frac (170164264788147347381953125) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-117655035196992826447240114091459 : Int) * 541716950925898101504868352 + (170164264788147347381953125 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (-63202470464785675285015114091459 : Int) * 173349424296287392481557872640000 * 541716950925898101504868352 := rfl
  have hBridge77 : ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.hi)) = N3.frac (-63202470464785675285015114091459) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346698848592574784963115745280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-400877311608 : Int) * 346698848592574784963115745280000 ≤ (-126404940930301246187063328125387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175763349523230106841452210290688 rfl
  have hInt80 : (-126404940930301246187063328125387 : Int) * 1099511627776 < ((-400877311608 : Int)+1) * 346698848592574784963115745280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170935499069344678121663534989311 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.lo))) = N3.frac (-400877311608) 1099511627776 := root129_rdn_cert (-400877311608 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-400877311605 : Int)-1) * 173349424296287392481557872640000 < (-63202470464785675285015114091459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142447185164356083165301431074815 rfl
  have hInt84 : (-63202470464785675285015114091459 : Int) * 1099511627776 ≤ (-400877311605 : Int) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30902239131931309316256441565184 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.hi))) = N3.frac (-400877311605) 1099511627776 := root129_rup_cert (-400877311605 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P02.g.lo = N3.frac (-50109663951) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-400877311608 : Int) * 137438953472 = (-50109663951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.lo))) = q11EdgeS003G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P02.g.hi = N3.frac (-400877311605) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-400877311605 : Int) * 1099511627776 = (-400877311605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P02AtanValue.hi))) = q11EdgeS003G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P02.l.lo = N3.frac (703310658353) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (703310658353 : Int) * 1099511627776 = (703310658353 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.lo) = q11EdgeS003G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P02.l.hi = N3.frac (351655329177) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (351655329177 : Int) * 549755813888 = (351655329177 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P02LogValue.hi) = q11EdgeS003G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P02.a.lo = N3.frac (800892679297) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800892679297 : Int) * 549755813888 = (800892679297 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G003082P02AtanValue.lo = q11EdgeS003G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P02.a.hi = N3.frac (400446339649) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (400446339649 : Int) * 274877906944 = (400446339649 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G003082P02AtanValue.hi = q11EdgeS003G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P02_exact : edge (q11EdgeS003G003082X - pinnedEdge 2) q11EdgeS003G003082Y = q11EdgeS003G003082P02 := by
  rw [q11EdgeS003G003082P02U_exact]
  exact q11EdgeS003G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
