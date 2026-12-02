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
def q11EdgeS003G003082E2U : Rat := ((120934789149517834969 : Rat) / 315320765905721405000)
def q11EdgeS003G003082E2LogArgument : Rat := ((19247841503573842907437506055817119230961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082E2AtanArgument : Rat := ((120934789149517834969 : Rat) / 67989839512500000000)
theorem q11EdgeS003G003082E2U_exact : q11EdgeS003G003082X - 2 = q11EdgeS003G003082E2U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 1 - (2 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (120934789149517834969 : Int) * 315320765905721405000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082X - (2 : Rat)) = N3.frac (120934789149517834969) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082E2U = N3.frac (120934789149517834969) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (120934789149517834969 : Int) * 315320765905721405000 = (120934789149517834969 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - (2 : Rat)) = q11EdgeS003G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082E2LogArgument_exact : q11EdgeS003G003082E2U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082E2LogArgument := by
  have hBridge1 : q11EdgeS003G003082E2U = N3.frac (120934789149517834969) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (120934789149517834969 : Int) * (120934789149517834969 : Int) * (99427185411370758423280913475174025000000 : Int) = (14625223226638336669781256055817119230961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082E2U * q11EdgeS003G003082E2U) = N3.frac (14625223226638336669781256055817119230961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2U ^ 2) = (q11EdgeS003G003082E2U * q11EdgeS003G003082E2U) := pow_two q11EdgeS003G003082E2U
  have hBridge8 : (q11EdgeS003G003082E2U ^ 2) = N3.frac (14625223226638336669781256055817119230961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14625223226638336669781256055817119230961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082E2U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082E2LogArgument = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 = (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082E2U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082E2AtanArgument_exact : q11EdgeS003G003082E2U / q11EdgeS003G003082Y = q11EdgeS003G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G003082E2U = N3.frac (120934789149517834969) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (120934789149517834969 : Int) * 63064153181144281 * (67989839512500000000 : Int) = (120934789149517834969 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082E2U / q11EdgeS003G003082Y) = N3.frac (120934789149517834969) (67989839512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082E2AtanArgument = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hInt10 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120934789149517834969 : Int) * 67989839512500000000 = (120934789149517834969 : Int) * 67989839512500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082E2U / q11EdgeS003G003082Y) = q11EdgeS003G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082E2LogK : Int := -2
def q11EdgeS003G003082E2LogDown : Rat := ((212851499871 : Rat) / 274877906944)
def q11EdgeS003G003082E2LogUp : Rat := ((851405999485 : Rat) / 1099511627776)
def q11EdgeS003G003082E2LogY : Rat := ((-62026407073 : Rat) / 487729406815)
theorem q11EdgeS003G003082E2LogK_exact : logRed q11EdgeS003G003082E2LogArgument = q11EdgeS003G003082E2LogK := by
  have hBridge1 : q11EdgeS003G003082E2LogArgument = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9163433575332039566884742619876719514641 : Int) * 19247841503573842907437506055817119230961 + (-1773924469014962309772728291358822920764 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082E2LogArgument.num = (19247841503573842907437506055817119230961 : Int) ∧ q11EdgeS003G003082E2LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (9163433575332039566884742619876719514641) (-1773924469014962309772728291358822920764) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19247841503573842907437506055817119230961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19247841503573842907437506055817119230961 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19247841503573842907437506055817119230961 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12428398176421344802910114184396753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19247841503573842907437506055817119230961 : Int) * 8 * (12428398176421344802910114184396753125000 : Int) = (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G003082E2LogArgument / pow2z (-3 : Int)) = N3.frac (19247841503573842907437506055817119230961) (12428398176421344802910114184396753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12428398176421344802910114184396753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12428398176421344802910114184396753124999 rfl
  have hInt42 : (4 : Int) * 12428398176421344802910114184396753125000 < (19247841503573842907437506055817119230961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8029931805036149510672061429864345192882 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G003082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19247841503573842907437506055817119230961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G003082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G003082E2LogDown_exact : rdn (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK) = q11EdgeS003G003082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G003082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G003082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G003082E2LogArgument = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := rfl
  have hInt11 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19247841503573842907437506055817119230961 : Int) * 4 * (24856796352842689605820228368793506250000 : Int) = (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK) = N3.frac (19247841503573842907437506055817119230961) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24856796352842689605820228368793506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (851405999484 : Int) * 24856796352842689605820228368793506250000 ≤ (19247841503573842907437506055817119230961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6651268106175262467572135410951631772736 rfl
  have hInt19 : (19247841503573842907437506055817119230961 : Int) * 1099511627776 < ((851405999484 : Int)+1) * 24856796352842689605820228368793506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18205528246667427138248092957841874477263 rfl
  have hBridge20 : (rdn (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK)) = N3.frac (851405999484) 1099511627776 := root129_rdn_cert (851405999484 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G003082E2LogDown = N3.frac (212851499871) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (851405999484 : Int) * 274877906944 = (212851499871 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK)) = q11EdgeS003G003082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G003082E2LogUp_exact : rup (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK) = q11EdgeS003G003082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G003082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G003082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G003082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G003082E2LogArgument = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := rfl
  have hInt18 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24856796352842689605820228368793506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19247841503573842907437506055817119230961 : Int) * 4 * (24856796352842689605820228368793506250000 : Int) = (19247841503573842907437506055817119230961 : Int) * 99427185411370758423280913475174025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK) = N3.frac (19247841503573842907437506055817119230961) (24856796352842689605820228368793506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24856796352842689605820228368793506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((851405999485 : Int)-1) * 24856796352842689605820228368793506250000 < (19247841503573842907437506055817119230961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6651268106175262467572135410951631772735 rfl
  have hInt26 : (19247841503573842907437506055817119230961 : Int) * 1099511627776 ≤ (851405999485 : Int) * 24856796352842689605820228368793506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18205528246667427138248092957841874477264 rfl
  have hBridge27 : (rup (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK)) = N3.frac (851405999485) 1099511627776 := root129_rup_cert (851405999485 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G003082E2LogUp = N3.frac (851405999485) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (851405999485 : Int) * 1099511627776 = (851405999485 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G003082E2LogArgument / pow2z q11EdgeS003G003082E2LogK)) = q11EdgeS003G003082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G003082E2LogY_exact : logCoordinate q11EdgeS003G003082E2LogDown = q11EdgeS003G003082E2LogY := by
  have hBridge1 : q11EdgeS003G003082E2LogDown = N3.frac (212851499871) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((212851499871 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-62026407073 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082E2LogDown - (1 : Rat)) = N3.frac (-62026407073) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((212851499871 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (487729406815 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082E2LogDown + (1 : Rat)) = N3.frac (487729406815) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62026407073 : Int) * 274877906944 * (487729406815 : Int) = (-62026407073 : Int) * 274877906944 * (487729406815 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082E2LogDown - (1 : Rat)) / (q11EdgeS003G003082E2LogDown + (1 : Rat))) = N3.frac (-62026407073) (487729406815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082E2LogDown = ((q11EdgeS003G003082E2LogDown - (1 : Rat)) / (q11EdgeS003G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082E2LogDown = N3.frac (-62026407073) (487729406815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt23 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62026407073 : Int) * 487729406815 = (-62026407073 : Int) * 487729406815 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082E2LogDown = q11EdgeS003G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082E2LogH0 : Rat := ((75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316 : Rat) / 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875)
def q11EdgeS003G003082E2LogH1 : Rat := ((106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129 : Rat) / 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875)
def q11EdgeS003G003082E2LogH2 : Rat := ((269643762649916800889266267182389356209818094013961303423921461627148576 : Rat) / 1332627721156570300450989870687087808392773698745636264245028841145171875)
def q11EdgeS003G003082E2LogH3 : Rat := ((810500491195249573629846927960965490189767316569 : Rat) / 5602101333810355131046476801188208923216649211875)
def q11EdgeS003G003082E2LogH4 : Rat := ((2651305193562698992732436 : Rat) / 23550117452939065075978275)
def q11EdgeS003G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082E2LogP1 : Rat := ((3847275174385504427329 : Rat) / 237879974272111768444225)
def q11EdgeS003G003082E2LogP2 : Rat := ((14801526267443013501608511323982260242074241 : Rat) / 56586882159700556879257341426143524476935850625)
def q11EdgeS003G003082E2LogP3 : Rat := ((56945544551748444211811004500934424824043450482568809187807332289 : Rat) / 13460886072288588893444342128152402104977512108541780446919483243890625)
def q11EdgeS003G003082E2LogP4 : Rat := ((219085179845805507250584315187988178495624652226060171303490110493421432529258155726081 : Rat) / 3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625)
def q11EdgeS003G003082E2LogP5 : Rat := ((842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649 : Rat) / 761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625)
def q11EdgeS003G003082E2LogP6 : Rat := ((3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521 : Rat) / 181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625)
theorem q11EdgeS003G003082E2LogH6_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 6 0 = q11EdgeS003G003082E2LogH6 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082E2LogH5_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 5 1 = q11EdgeS003G003082E2LogH5 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 237879974272111768444225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH6)) = q11EdgeS003G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 5 0 q11EdgeS003G003082E2LogH6 q11EdgeS003G003082E2LogH5 q11EdgeS003G003082E2LogH6_exact hBridge32
theorem q11EdgeS003G003082E2LogH4_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 4 2 = q11EdgeS003G003082E2LogH4 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH4 = N3.frac (2651305193562698992732436) (23550117452939065075978275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2616679716993229452886475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (1 : Int) * (2616679716993229452886475 : Int) = (3847275174385504427329 : Int) * 237879974272111768444225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH5) = N3.frac (3847275174385504427329) (2616679716993229452886475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2616679716993229452886475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23550117452939065075978275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2616679716993229452886475 + (3847275174385504427329 : Int) * 9) * (23550117452939065075978275 : Int) = (2651305193562698992732436 : Int) * 9 * 2616679716993229452886475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH5)) = N3.frac (2651305193562698992732436) (23550117452939065075978275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23550117452939065075978275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23550117452939065075978275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2651305193562698992732436 : Int) * 23550117452939065075978275 = (2651305193562698992732436 : Int) * 23550117452939065075978275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH5)) = q11EdgeS003G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 4 1 q11EdgeS003G003082E2LogH5 q11EdgeS003G003082E2LogH4 q11EdgeS003G003082E2LogH5_exact hBridge32
theorem q11EdgeS003G003082E2LogH3_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 3 3 = q11EdgeS003G003082E2LogH3 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH3 = N3.frac (810500491195249573629846927960965490189767316569) (5602101333810355131046476801188208923216649211875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH4 = N3.frac (2651305193562698992732436) (23550117452939065075978275) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23550117452939065075978275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (2651305193562698992732436 : Int) * (5602101333810355131046476801188208923216649211875 : Int) = (10200300650913126337493099219792786873103143444 : Int) * 237879974272111768444225 * 23550117452939065075978275 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH4) = N3.frac (10200300650913126337493099219792786873103143444) (5602101333810355131046476801188208923216649211875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5602101333810355131046476801188208923216649211875 + (10200300650913126337493099219792786873103143444 : Int) * 7) * (5602101333810355131046476801188208923216649211875 : Int) = (810500491195249573629846927960965490189767316569 : Int) * 7 * 5602101333810355131046476801188208923216649211875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH4)) = N3.frac (810500491195249573629846927960965490189767316569) (5602101333810355131046476801188208923216649211875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (810500491195249573629846927960965490189767316569 : Int) * 5602101333810355131046476801188208923216649211875 = (810500491195249573629846927960965490189767316569 : Int) * 5602101333810355131046476801188208923216649211875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH4)) = q11EdgeS003G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 3 2 q11EdgeS003G003082E2LogH4 q11EdgeS003G003082E2LogH3 q11EdgeS003G003082E2LogH4_exact hBridge32
theorem q11EdgeS003G003082E2LogH2_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 2 4 = q11EdgeS003G003082E2LogH2 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH2 = N3.frac (269643762649916800889266267182389356209818094013961303423921461627148576) (1332627721156570300450989870687087808392773698745636264245028841145171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH3 = N3.frac (810500491195249573629846927960965490189767316569) (5602101333810355131046476801188208923216649211875) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5602101333810355131046476801188208923216649211875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (810500491195249573629846927960965490189767316569 : Int) * (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) = (3118218418602740799068293044971794531263354264834050574915693398114201 : Int) * 237879974272111768444225 * 5602101333810355131046476801188208923216649211875 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH3) = N3.frac (3118218418602740799068293044971794531263354264834050574915693398114201) (1332627721156570300450989870687087808392773698745636264245028841145171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1332627721156570300450989870687087808392773698745636264245028841145171875 + (3118218418602740799068293044971794531263354264834050574915693398114201 : Int) * 5) * (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) = (269643762649916800889266267182389356209818094013961303423921461627148576 : Int) * 5 * 1332627721156570300450989870687087808392773698745636264245028841145171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH3)) = N3.frac (269643762649916800889266267182389356209818094013961303423921461627148576) (1332627721156570300450989870687087808392773698745636264245028841145171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269643762649916800889266267182389356209818094013961303423921461627148576 : Int) * 1332627721156570300450989870687087808392773698745636264245028841145171875 = (269643762649916800889266267182389356209818094013961303423921461627148576 : Int) * 1332627721156570300450989870687087808392773698745636264245028841145171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH3)) = q11EdgeS003G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 2 3 q11EdgeS003G003082E2LogH3 q11EdgeS003G003082E2LogH2 q11EdgeS003G003082E2LogH3_exact hBridge32
theorem q11EdgeS003G003082E2LogH1_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 1 5 = q11EdgeS003G003082E2LogH1 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH1 = N3.frac (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129) (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH2 = N3.frac (269643762649916800889266267182389356209818094013961303423921461627148576) (1332627721156570300450989870687087808392773698745636264245028841145171875) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1332627721156570300450989870687087808392773698745636264245028841145171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (269643762649916800889266267182389356209818094013961303423921461627148576 : Int) * (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) = (1037393753970922225529968208642769810421020403315482246359648672251127610838298784310077833504 : Int) * 237879974272111768444225 * 1332627721156570300450989870687087808392773698745636264245028841145171875 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH2) = N3.frac (1037393753970922225529968208642769810421020403315482246359648672251127610838298784310077833504) (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 + (1037393753970922225529968208642769810421020403315482246359648672251127610838298784310077833504 : Int) * 3) * (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) = (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129 : Int) * 3 * 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH2)) = N3.frac (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129) (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129 : Int) * 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 = (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129 : Int) * 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH2)) = q11EdgeS003G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 1 4 q11EdgeS003G003082E2LogH2 q11EdgeS003G003082E2LogH1 q11EdgeS003G003082E2LogH2_exact hBridge32
theorem q11EdgeS003G003082E2LogH0_exact : hsum (q11EdgeS003G003082E2LogY ^ 2) 0 6 = q11EdgeS003G003082E2LogH0 := by
  have hBridge1 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt2 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge6 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge8 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082E2LogH0 = N3.frac (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316) (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082E2LogH1 = N3.frac (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129) (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875) := rfl
  have hInt19 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3847275174385504427329 : Int) * (106705876428313548519585154014007870736016288024805568387999299617175750447432648960256403224129 : Int) * (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) = (410526869343698093692380470260353459862096942429654576285927896134533984366199448990434711654446191479369159379821441 : Int) * 237879974272111768444225 * 317005448023027878882165557416095302776785802864470258424918952834773868509783050527838976171875 := rfl
  have hBridge23 : ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH1) = N3.frac (410526869343698093692380470260353459862096942429654576285927896134533984366199448990434711654446191479369159379821441) (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 + (410526869343698093692380470260353459862096942429654576285927896134533984366199448990434711654446191479369159379821441 : Int) * 1) * (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) = (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316 : Int) * 1 * 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH1)) = N3.frac (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316) (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316 : Int) * 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 = (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316 : Int) * 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082E2LogY ^ 2) * q11EdgeS003G003082E2LogH1)) = q11EdgeS003G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 0 5 q11EdgeS003G003082E2LogH1 q11EdgeS003G003082E2LogH0 q11EdgeS003G003082E2LogH1_exact hBridge32
theorem q11EdgeS003G003082E2LogP0_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082E2LogP0 := by
  have hBridge1 : q11EdgeS003G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082E2LogP1_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082E2LogP1 := by
  have hBridge1 : q11EdgeS003G003082E2LogP1 = N3.frac (3847275174385504427329) (237879974272111768444225) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3847275174385504427329 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 1 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP0 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3847275174385504427329 : Int) * 237879974272111768444225 = (3847275174385504427329 : Int) * 237879974272111768444225 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP0 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 0 q11EdgeS003G003082E2LogP0 q11EdgeS003G003082E2LogP1 q11EdgeS003G003082E2LogP0_exact hBridge19
theorem q11EdgeS003G003082E2LogP2_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082E2LogP2 := by
  have hBridge1 : q11EdgeS003G003082E2LogP2 = N3.frac (14801526267443013501608511323982260242074241) (56586882159700556879257341426143524476935850625) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP1 = N3.frac (3847275174385504427329) (237879974272111768444225) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56586882159700556879257341426143524476935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3847275174385504427329 : Int) * (3847275174385504427329 : Int) * (56586882159700556879257341426143524476935850625 : Int) = (14801526267443013501608511323982260242074241 : Int) * 237879974272111768444225 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP1 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (14801526267443013501608511323982260242074241) (56586882159700556879257341426143524476935850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56586882159700556879257341426143524476935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56586882159700556879257341426143524476935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14801526267443013501608511323982260242074241 : Int) * 56586882159700556879257341426143524476935850625 = (14801526267443013501608511323982260242074241 : Int) * 56586882159700556879257341426143524476935850625 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP1 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 1 q11EdgeS003G003082E2LogP1 q11EdgeS003G003082E2LogP2 q11EdgeS003G003082E2LogP1_exact hBridge19
theorem q11EdgeS003G003082E2LogP3_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082E2LogP3 := by
  have hBridge1 : q11EdgeS003G003082E2LogP3 = N3.frac (56945544551748444211811004500934424824043450482568809187807332289) (13460886072288588893444342128152402104977512108541780446919483243890625) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP2 = N3.frac (14801526267443013501608511323982260242074241) (56586882159700556879257341426143524476935850625) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (56586882159700556879257341426143524476935850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13460886072288588893444342128152402104977512108541780446919483243890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14801526267443013501608511323982260242074241 : Int) * (3847275174385504427329 : Int) * (13460886072288588893444342128152402104977512108541780446919483243890625 : Int) = (56945544551748444211811004500934424824043450482568809187807332289 : Int) * 56586882159700556879257341426143524476935850625 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP2 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (56945544551748444211811004500934424824043450482568809187807332289) (13460886072288588893444342128152402104977512108541780446919483243890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13460886072288588893444342128152402104977512108541780446919483243890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13460886072288588893444342128152402104977512108541780446919483243890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56945544551748444211811004500934424824043450482568809187807332289 : Int) * 13460886072288588893444342128152402104977512108541780446919483243890625 = (56945544551748444211811004500934424824043450482568809187807332289 : Int) * 13460886072288588893444342128152402104977512108541780446919483243890625 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP2 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 2 q11EdgeS003G003082E2LogP2 q11EdgeS003G003082E2LogP3 q11EdgeS003G003082E2LogP2_exact hBridge19
theorem q11EdgeS003G003082E2LogP4_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082E2LogP4 := by
  have hBridge1 : q11EdgeS003G003082E2LogP4 = N3.frac (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081) (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP3 = N3.frac (56945544551748444211811004500934424824043450482568809187807332289) (13460886072288588893444342128152402104977512108541780446919483243890625) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (13460886072288588893444342128152402104977512108541780446919483243890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56945544551748444211811004500934424824043450482568809187807332289 : Int) * (3847275174385504427329 : Int) * (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 : Int) = (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081 : Int) * 13460886072288588893444342128152402104977512108541780446919483243890625 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP3 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081) (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081 : Int) * 3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 = (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081 : Int) * 3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP3 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 3 q11EdgeS003G003082E2LogP3 q11EdgeS003G003082E2LogP4 q11EdgeS003G003082E2LogP3_exact hBridge19
theorem q11EdgeS003G003082E2LogP5_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082E2LogP5 := by
  have hBridge1 : q11EdgeS003G003082E2LogP5 = N3.frac (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649) (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP4 = N3.frac (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081) (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219085179845805507250584315187988178495624652226060171303490110493421432529258155726081 : Int) * (3847275174385504427329 : Int) * (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 : Int) = (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649 : Int) * 3202075232555837160425914721374700028048341443075457155807262149846200692018010611392312890625 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP4 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649) (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649 : Int) * 761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 = (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649 : Int) * 761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP4 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 4 q11EdgeS003G003082E2LogP4 q11EdgeS003G003082E2LogP5 q11EdgeS003G003082E2LogP4_exact hBridge19
theorem q11EdgeS003G003082E2LogP6_exact : (q11EdgeS003G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082E2LogP6 := by
  have hBridge1 : q11EdgeS003G003082E2LogP6 = N3.frac (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521) (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625) := rfl
  have hBridge2 : q11EdgeS003G003082E2LogP5 = N3.frac (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649) (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625) := rfl
  have hBridge3 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hInt4 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge8 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge10 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge9.trans hBridge8
  have hInt11 : (761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (842880973496550982870378257411888925858872411862282747174646833044104762194112294131023852973479558094467649 : Int) * (3847275174385504427329 : Int) * (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 : Int) = (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521 : Int) * 761709573937748851492572301472542937370637715426472127764253950841758850488637998673000351942163809872909568837890625 * 237879974272111768444225 := rfl
  have hBridge15 : (q11EdgeS003G003082E2LogP5 * (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521) (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521 : Int) * 181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 = (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521 : Int) * 181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 := rfl
  have hBridge19 : (q11EdgeS003G003082E2LogP5 * (q11EdgeS003G003082E2LogY ^ 2)) = q11EdgeS003G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2LogY ^ 2) 5 q11EdgeS003G003082E2LogP5 q11EdgeS003G003082E2LogP6 q11EdgeS003G003082E2LogP5_exact hBridge19
def q11EdgeS003G003082E2LogPositive : QI := ⟨((-1805427391051 : Rat) / 1099511627776), ((-902713695519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082E2LogPositive_exact : logPos q11EdgeS003G003082E2LogArgument q11EdgeS003G003082E2LogK = q11EdgeS003G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082E2LogArgument q11EdgeS003G003082E2LogK q11EdgeS003G003082E2LogDown q11EdgeS003G003082E2LogUp q11EdgeS003G003082E2LogY q11EdgeS003G003082E2LogH0 q11EdgeS003G003082E2LogP6 q11EdgeS003G003082E2LogPositive
    q11EdgeS003G003082E2LogDown_exact q11EdgeS003G003082E2LogUp_exact q11EdgeS003G003082E2LogY_exact q11EdgeS003G003082E2LogH0_exact q11EdgeS003G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2LogDown = N3.frac (212851499871) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G003082E2LogUp = N3.frac (851405999485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082E2LogY = N3.frac (-62026407073) (487729406815) := rfl
  have hBridge7 : q11EdgeS003G003082E2LogH0 = N3.frac (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316) (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875) := rfl
  have hBridge8 : q11EdgeS003G003082E2LogP6 = N3.frac (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521) (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (212851499871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212851499870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (487729406815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487729406814 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62026407073 : Int) * 1 < (0 : Int) * 487729406815 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62026407072 rfl
  have hBridge16 : q11EdgeS003G003082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G003082E2LogY) = N3.frac (62026407073) (487729406815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62026407073) (487729406815))
  have hInt18 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62026407073 : Int) * (75819774689180834391457038316042104259555230769650395224947069029468660182741361317617469553928663368897416474330993316 : Int) * (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) = (-4702828209054272482874312492181785985010679993644790508117902308500054149390622246160716813048163000522014721414870646758658124068 : Int) * 487729406815 * 75409247819837136297764657845781750799693133827220740648661141133334126198375161868627034842274217177418047314951171875 := rfl
  have hBridge22 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0) = N3.frac (-4702828209054272482874312492181785985010679993644790508117902308500054149390622246160716813048163000522014721414870646758658124068) (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4702828209054272482874312492181785985010679993644790508117902308500054149390622246160716813048163000522014721414870646758658124068 : Int) * (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) = (-9405656418108544965748624984363571970021359987289581016235804617000108298781244492321433626096326001044029442829741293517316248136 : Int) * 1 * 36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) = N3.frac (-9405656418108544965748624984363571970021359987289581016235804617000108298781244492321433626096326001044029442829741293517316248136) (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88374351224387763273986439773260356977335216042367692308254069081687388524127524822966778890468633697695072683668880218564285070779025196543948974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62026407073 : Int) * (3242795044295166918016803443138239015663549647830645068782183739852546218765073078327596962231192742386316463611541663510861979521 : Int) * (88374351224387763273986439773260356977335216042367692308254069081687388524127524822966778890468633697695072683668880218564285070779025196543948974609375 : Int) = (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 487729406815 * 181195453851132913616680957669518447031421520874546475049935151779612484189118894768536633311199771188426680931149628611233126576386962890625 := rfl
  have hBridge32 : ((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) = N3.frac (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033) (88374351224387763273986439773260356977335216042367692308254069081687388524127524822966778890468633697695072683668880218564285070779025196543948974609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (487729406815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62026407073 : Int) * (-62026407073 : Int) * (237879974272111768444225 : Int) = (3847275174385504427329 : Int) * 487729406815 * 487729406815 := rfl
  have hBridge37 : (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) = N3.frac (3847275174385504427329) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G003082E2LogY ^ 2) = (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogY) := pow_two q11EdgeS003G003082E2LogY
  have hBridge39 : (q11EdgeS003G003082E2LogY ^ 2) = N3.frac (3847275174385504427329) (237879974272111768444225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 237879974272111768444225 - (3847275174385504427329 : Int) * 1) * (237879974272111768444225 : Int) = (234032699097726264016896 : Int) * 1 * 237879974272111768444225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2)) = N3.frac (234032699097726264016896) (237879974272111768444225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (88374351224387763273986439773260356977335216042367692308254069081687388524127524822966778890468633697695072683668880218564285070779025196543948974609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237879974272111768444225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86945057108485915650832799885219797602381200815398800903205738485943164663253513047470397983144362203573955633796289523932223186583371015782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (234032699097726264016896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 237879974272111768444225 * (86945057108485915650832799885219797602381200815398800903205738485943164663253513047470397983144362203573955633796289523932223186583371015782400000000000 : Int) = (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 88374351224387763273986439773260356977335216042367692308254069081687388524127524822966778890468633697695072683668880218564285070779025196543948974609375 * (234032699097726264016896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))) = N3.frac (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033) (86945057108485915650832799885219797602381200815398800903205738485943164663253513047470397983144362203573955633796289523932223186583371015782400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (86945057108485915650832799885219797602381200815398800903205738485943164663253513047470397983144362203573955633796289523932223186583371015782400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * (43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 : Int) = (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 1 * 86945057108485915650832799885219797602381200815398800903205738485943164663253513047470397983144362203573955633796289523932223186583371015782400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2)))) = N3.frac (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033) (43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G003082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G003082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G003082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G003082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((851405999485 : Int) * 274877906944 - (212851499871 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (851405999484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (212851499871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (851405999484 : Int) = (1 : Int) * 1099511627776 * (212851499871 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) / q11EdgeS003G003082E2LogDown) = N3.frac (1) (851405999484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9405656418108544965748624984363571970021359987289581016235804617000108298781244492321433626096326001044029442829741293517316248136 : Int) * 43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 - (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125) * (286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000 : Int) = (-73374371945187347430290319239795147717742416101769618599892540328526058417910794912786767418000152583740946274542913232253372113277621955495889002393613 : Int) * 36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 * 43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) = N3.frac (-73374371945187347430290319239795147717742416101769618599892540328526058417910794912786767418000152583740946274542913232253372113277621955495889002393613) (286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G003082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73374371945187347430290319239795147717742416101769618599892540328526058417910794912786767418000152583740946274542913232253372113277621955495889002393613 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000) * (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Int) = (-23004303313204700875173274657314084978301298127617635963909906657167314843948155282566468261654030618353729098215623606419121796509559633871157349232953512390969 : Int) * 286918688458003521647748239621225332087857962690816042980578937003612443388736593056652313344376395271794053591527755428976336515725124352081920000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogK : Rat) * L2.hi)) = N3.frac (-23004303313204700875173274657314084978301298127617635963909906657167314843948155282566468261654030618353729098215623606419121796509559633871157349232953512390969) (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9405656418108544965748624984363571970021359987289581016235804617000108298781244492321433626096326001044029442829741293517316248136 : Int) * 43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 + (201138925471759089623393068218320421797918153664489382400463813017975564760669334110940743229230167377576886396971274962024315498888135552033 : Int) * 36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125) * (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) = (-366871859712661568070315496283831796086302932670185494857606402404199680430367587289729661038678673865575540325794491659066756418894504954552828065533887 : Int) * 36779307707534498476417061781594569067486484045578782536636456688902050193929868715015070662094741029510587830196738539282861328125 * 43472528554242957825416399942609898801190600407699400451602869242971582331626756523735198991572181101786977816898144761966111593291685507891200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) = N3.frac (-366871859712661568070315496283831796086302932670185494857606402404199680430367587289729661038678673865575540325794491659066756418894504954552828065533887) (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (851405999484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-366871859712661568070315496283831796086302932670185494857606402404199680430367587289729661038678673865575540325794491659066756418894504954552828065533887 : Int) * 851405999484 + (1 : Int) * 1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000) * (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) = (-366871859710976598216732761310520082938480424202174106421363344864078619061619269937940015770960665624073396543657559972491496757325622813778428065533887 : Int) * 1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 * 851405999484 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) / q11EdgeS003G003082E2LogDown)) = N3.frac (-366871859710976598216732761310520082938480424202174106421363344864078619061619269937940015770960665624073396543657559972491496757325622813778428065533887) (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G003082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-366871859710976598216732761310520082938480424202174106421363344864078619061619269937940015770960665624073396543657559972491496757325622813778428065533887 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000) * (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Int) = (-23004303313058605768360891632186783309681091694972262527396450246957746157837408270886488322660598360295156266550577023006101246265636152250153635252568461184711 : Int) * 1434593442290017608238741198106126660439289813454080214902894685018062216943682965283261566721881976358970267957638777144881682578625621760409600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) / q11EdgeS003G003082E2LogDown)) + ((q11EdgeS003G003082E2LogK : Rat) * L2.lo)) = N3.frac (-23004303313058605768360891632186783309681091694972262527396450246957746157837408270886488322660598360295156266550577023006101246265636152250153635252568461184711) (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1805427391051 : Int) * 14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 ≤ (-23004303313204700875173274657314084978301298127617635963909906657167314843948155282566468261654030618353729098215623606419121796509559633871157349232953512390969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8553578448935257604713001336481125466777190074257246652997710273166821762053637403825352218361473638919513882837475714942715022059303464553978570869089088045056 rfl
  have hInt115 : (-23004303313204700875173274657314084978301298127617635963909906657167314843948155282566468261654030618353729098215623606419121796509559633871157349232953512390969 : Int) * 1099511627776 < ((-1805427391051 : Int)+1) * 14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5456123135928195600743455676274017701575249510255255445663370635212692075287016554018999019156905036461055140186340468112770159372587372950021429130910911954943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogK : Rat) * L2.hi))) = N3.frac (-1805427391051) 1099511627776 := root129_rdn_cert (-1805427391051 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1805427391038 : Int)-1) * 14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 < (-23004303313058605768360891632186783309681091694972262527396450246957746157837408270886488322660598360295156266550577023006101246265636152250153635252568461184711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070428131965665730546084466623522129608567996408673186609190729117705133548217023387014399309637229837690937869268429912393974775626084020674357918934985867263 rfl
  have hInt119 : (-23004303313058605768360891632186783309681091694972262527396450246957746157837408270886488322660598360295156266550577023006101246265636152250153635252568461184711 : Int) * 1099511627776 ≤ (-1805427391038 : Int) * 14009701584863453205456457012755143168352439584512502098661080908379513837340653957844351237518378675380569023023816183055485181431890837504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12939273452897787474910372546131621038743871588103828912051890179261808703792436934457336838208741445542878085154547753143091206656264753483325642081065014132736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) / q11EdgeS003G003082E2LogDown)) + ((q11EdgeS003G003082E2LogK : Rat) * L2.lo))) = N3.frac (-1805427391038) 1099511627776 := root129_rup_cert (-1805427391038 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G003082E2LogPositive.lo = N3.frac (-1805427391051) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G003082E2LogPositive.hi = N3.frac (-902713695519) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1805427391051 : Int) * 1099511627776 = (-1805427391051 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogK : Rat) * L2.hi))) = q11EdgeS003G003082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1805427391038 : Int) * 549755813888 = (-902713695519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G003082E2LogY * q11EdgeS003G003082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G003082E2LogY) * q11EdgeS003G003082E2LogP6) / ((1 : Rat) - (q11EdgeS003G003082E2LogY ^ 2))))) + ((q11EdgeS003G003082E2LogUp - q11EdgeS003G003082E2LogDown) / q11EdgeS003G003082E2LogDown)) + ((q11EdgeS003G003082E2LogK : Rat) * L2.lo))) = q11EdgeS003G003082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G003082E2LogValue : QI := ⟨((-1805427391051 : Rat) / 1099511627776), ((-902713695519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082E2LogValue_exact : logI q11EdgeS003G003082E2LogArgument = q11EdgeS003G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082E2LogArgument q11EdgeS003G003082E2LogK q11EdgeS003G003082E2LogPositive q11EdgeS003G003082E2LogValue q11EdgeS003G003082E2LogK_exact q11EdgeS003G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2LogArgument = N3.frac (19247841503573842907437506055817119230961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (19247841503573842907437506055817119230961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19247841503573842907437506055817119230960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082E2LogPositive.lo = N3.frac (-1805427391051) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G003082E2LogPositive.hi = N3.frac (-902713695519) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082E2LogValue.lo = N3.frac (-1805427391051) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G003082E2LogValue.hi = N3.frac (-902713695519) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1805427391051 : Int) * 1099511627776 = (-1805427391051 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G003082E2LogPositive.lo = q11EdgeS003G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-902713695519 : Int) * 549755813888 = (-902713695519 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082E2LogPositive.hi = q11EdgeS003G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082E2AtanMagnitude : Rat := ((120934789149517834969 : Rat) / 67989839512500000000)
def q11EdgeS003G003082E2AtanReduced : Rat := ((67989839512500000000 : Rat) / 120934789149517834969)
def q11EdgeS003G003082E2AtanRatio : Rat := ((15044889875482165031 : Rat) / 309859417811535669938)
def q11EdgeS003G003082E2AtanDown : Rat := ((53385601359 : Rat) / 1099511627776)
def q11EdgeS003G003082E2AtanUp : Rat := ((3336600085 : Rat) / 68719476736)
def q11EdgeS003G003082E2AtanIndex : Nat := 2
theorem q11EdgeS003G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082E2AtanArgument = q11EdgeS003G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082E2AtanArgument = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (0 : Int) * 67989839512500000000 ≤ (120934789149517834969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120934789149517834969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082E2AtanMagnitude = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120934789149517834969 : Int) * 67989839512500000000 = (120934789149517834969 : Int) * 67989839512500000000 := rfl
  have hBridge11 : q11EdgeS003G003082E2AtanArgument = q11EdgeS003G003082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082E2AtanMagnitude = q11EdgeS003G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G003082E2AtanMagnitude = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt5 : (1 : Int) * 67989839512500000000 < (120934789149517834969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52944949637017834968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (67989839512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 67989839512500000000 * (120934789149517834969 : Int) = (67989839512500000000 : Int) * 1 * (120934789149517834969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082E2AtanMagnitude) = N3.frac (67989839512500000000) (120934789149517834969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082E2AtanReduced = N3.frac (67989839512500000000) (120934789149517834969) := rfl
  have hInt14 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (67989839512500000000 : Int) * 120934789149517834969 = (67989839512500000000 : Int) * 120934789149517834969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082E2AtanMagnitude) = q11EdgeS003G003082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082E2AtanIndex_exact : atIdx q11EdgeS003G003082E2AtanReduced = q11EdgeS003G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G003082E2AtanReduced = N3.frac (67989839512500000000) (120934789149517834969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (120934789149517834969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120934789149517834968 rfl
  have hInt12 : (1 : Int) * 120934789149517834969 ≤ (67989839512500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422983926950482165031 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (120934789149517834969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120934789149517834968 rfl
  have hInt24 : (3 : Int) * 120934789149517834969 ≤ (67989839512500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181114348651446495093 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G003082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (120934789149517834969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120934789149517834968 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (67989839512500000000 : Int) * 8 < (5 : Int) * 120934789149517834969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60755229647589174844 rfl
  have hBridge37 : q11EdgeS003G003082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G003082E2AtanIndex]
theorem q11EdgeS003G003082E2AtanRatio_exact : (q11EdgeS003G003082E2AtanReduced - (q11EdgeS003G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082E2AtanReduced * ((q11EdgeS003G003082E2AtanIndex : Rat) / 4)) = q11EdgeS003G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G003082E2AtanReduced = N3.frac (67989839512500000000) (120934789149517834969) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G003082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G003082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241869578299035669938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((67989839512500000000 : Int) * 2 - (1 : Int) * 120934789149517834969) * (241869578299035669938 : Int) = (15044889875482165031 : Int) * 120934789149517834969 * 2 := rfl
  have hBridge16 : (q11EdgeS003G003082E2AtanReduced - ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15044889875482165031) (241869578299035669938) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67989839512500000000 : Int) * (1 : Int) * (120934789149517834969 : Int) = (33994919756250000000 : Int) * 120934789149517834969 * 2 := rfl
  have hBridge22 : (q11EdgeS003G003082E2AtanReduced * ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (33994919756250000000) (120934789149517834969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 120934789149517834969 + (33994919756250000000 : Int) * 1) * (120934789149517834969 : Int) = (154929708905767834969 : Int) * 1 * 120934789149517834969 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082E2AtanReduced * ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (154929708905767834969) (120934789149517834969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (241869578299035669938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (120934789149517834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (309859417811535669938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154929708905767834969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15044889875482165031 : Int) * 120934789149517834969 * (309859417811535669938 : Int) = (15044889875482165031 : Int) * 241869578299035669938 * (154929708905767834969 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082E2AtanReduced - ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082E2AtanReduced * ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15044889875482165031) (309859417811535669938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082E2AtanRatio = N3.frac (15044889875482165031) (309859417811535669938) := rfl
  have hInt35 : (309859417811535669938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (309859417811535669938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15044889875482165031 : Int) * 309859417811535669938 = (15044889875482165031 : Int) * 309859417811535669938 := rfl
  have hBridge38 : ((q11EdgeS003G003082E2AtanReduced - ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082E2AtanReduced * ((q11EdgeS003G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082E2AtanDown_exact : rdn q11EdgeS003G003082E2AtanRatio = q11EdgeS003G003082E2AtanDown := by
  have hBridge1 : q11EdgeS003G003082E2AtanRatio = N3.frac (15044889875482165031) (309859417811535669938) := rfl
  have hInt2 : 0 < (309859417811535669938 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53385601359 : Int) * 309859417811535669938 ≤ (15044889875482165031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83589759172407255314 rfl
  have hInt4 : (15044889875482165031 : Int) * 1099511627776 < ((53385601359 : Int)+1) * 309859417811535669938 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226269658639128414623 rfl
  have hBridge5 : (rdn q11EdgeS003G003082E2AtanRatio) = N3.frac (53385601359) 1099511627776 := root129_rdn_cert (53385601359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53385601359 : Int) * 1099511627776 = (53385601359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082E2AtanRatio) = q11EdgeS003G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082E2AtanUp_exact : rup q11EdgeS003G003082E2AtanRatio = q11EdgeS003G003082E2AtanUp := by
  have hBridge1 : q11EdgeS003G003082E2AtanRatio = N3.frac (15044889875482165031) (309859417811535669938) := rfl
  have hInt2 : 0 < (309859417811535669938 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53385601360 : Int)-1) * 309859417811535669938 < (15044889875482165031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83589759172407255313 rfl
  have hInt4 : (15044889875482165031 : Int) * 1099511627776 ≤ (53385601360 : Int) * 309859417811535669938 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226269658639128414624 rfl
  have hBridge5 : (rup q11EdgeS003G003082E2AtanRatio) = N3.frac (53385601360) 1099511627776 := root129_rup_cert (53385601360 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082E2AtanUp = N3.frac (3336600085) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53385601360 : Int) * 68719476736 = (3336600085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082E2AtanRatio) = q11EdgeS003G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082E2AtanH0 : Rat := ((993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G003082E2AtanH1 : Rat := ((821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G003082E2AtanH2 : Rat := ((135818551055866250082466604079444114910998183177614648780873272229216497277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G003082E2AtanH3 : Rat := ((16047096995780380923273473187366120333626554119495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G003082E2AtanH4 : Rat := ((13272533813868762357946007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082E2AtanP1 : Rat := ((2850022432462062646881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G003082E2AtanP2 : Rat := ((8122627865536972441413791558826675699028161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G003082E2AtanP3 : Rat := ((23149671627321814114574492583475082571669008241910704991017815841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G003082E2AtanP4 : Rat := ((65977083441997712856017826024892573284476921662813806095428598363493374629719871041921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G003082E2AtanP5 : Rat := ((188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G003082E2AtanP6 : Rat := ((535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G003082E2AtanH6_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 6 0 = q11EdgeS003G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082E2AtanH5_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 5 1 = q11EdgeS003G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2850022432462062646881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH6)) = q11EdgeS003G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 5 0 q11EdgeS003G003082E2AtanH6 q11EdgeS003G003082E2AtanH5 q11EdgeS003G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce20b0097df09d1c : q11EdgeS003G003082E2AtanH4 = N3.frac (13272533813868762357946007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanH4_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 4 2 = q11EdgeS003G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH4 = N3.frac (13272533813868762357946007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce20b0097df09d1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2850022432462062646881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2850022432462062646881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH5) = N3.frac (-2850022432462062646881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2850022432462062646881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272533813868762357946007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH5)) = N3.frac (13272533813868762357946007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272533813868762357946007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272533813868762357946007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH5)) = q11EdgeS003G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 4 1 q11EdgeS003G003082E2AtanH5 q11EdgeS003G003082E2AtanH4 q11EdgeS003G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7b5967e9d01fd81 : q11EdgeS003G003082E2AtanH3 = N3.frac (16047096995780380923273473187366120333626554119495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanH3_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 3 3 = q11EdgeS003G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH3 = N3.frac (16047096995780380923273473187366120333626554119495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7b5967e9d01fd81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH4 = N3.frac (13272533813868762357946007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ce20b0097df09d1c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2850022432462062646881 : Int) * (13272533813868762357946007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4203002122793025281008567501856126084100550463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH4) = N3.frac (-4203002122793025281008567501856126084100550463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4203002122793025281008567501856126084100550463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16047096995780380923273473187366120333626554119495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH4)) = N3.frac (16047096995780380923273473187366120333626554119495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16047096995780380923273473187366120333626554119495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16047096995780380923273473187366120333626554119495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH4)) = q11EdgeS003G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 3 2 q11EdgeS003G003082E2AtanH4 q11EdgeS003G003082E2AtanH3 q11EdgeS003G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6ecf83462e84d33 : q11EdgeS003G003082E2AtanH2 = N3.frac (135818551055866250082466604079444114910998183177614648780873272229216497277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanH2_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 2 4 = q11EdgeS003G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH2 = N3.frac (135818551055866250082466604079444114910998183177614648780873272229216497277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6ecf83462e84d33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH3 = N3.frac (16047096995780380923273473187366120333626554119495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7b5967e9d01fd81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2850022432462062646881 : Int) * (16047096995780380923273473187366120333626554119495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-45734586413868659089460695552122161543615376361602198898081054063045095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH3) = N3.frac (-45734586413868659089460695552122161543615376361602198898081054063045095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-45734586413868659089460695552122161543615376361602198898081054063045095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135818551055866250082466604079444114910998183177614648780873272229216497277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH3)) = N3.frac (135818551055866250082466604079444114910998183177614648780873272229216497277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135818551055866250082466604079444114910998183177614648780873272229216497277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135818551055866250082466604079444114910998183177614648780873272229216497277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH3)) = q11EdgeS003G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 2 3 q11EdgeS003G003082E2AtanH3 q11EdgeS003G003082E2AtanH2 q11EdgeS003G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_870cdf8588e11b5f : q11EdgeS003G003082E2AtanH1 = N3.frac (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanH1_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 1 5 = q11EdgeS003G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH1 = N3.frac (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_870cdf8588e11b5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH2 = N3.frac (135818551055866250082466604079444114910998183177614648780873272229216497277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c6ecf83462e84d33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2850022432462062646881 : Int) * (135818551055866250082466604079444114910998183177614648780873272229216497277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-387085917253712777123167468332698841196965925706340929534120990366039146956776363736602149043037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH2) = N3.frac (-387085917253712777123167468332698841196965925706340929534120990366039146956776363736602149043037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-387085917253712777123167468332698841196965925706340929534120990366039146956776363736602149043037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH2)) = N3.frac (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH2)) = q11EdgeS003G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 1 4 q11EdgeS003G003082E2AtanH2 q11EdgeS003G003082E2AtanH1 q11EdgeS003G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9433c64076c6505e : q11EdgeS003G003082E2AtanH0 = N3.frac (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanH0_exact : hsum (-q11EdgeS003G003082E2AtanDown ^ 2) 0 6 = q11EdgeS003G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge8 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (-2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082E2AtanH0 = N3.frac (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9433c64076c6505e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082E2AtanH1 = N3.frac (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_870cdf8588e11b5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2850022432462062646881 : Int) * (821193751077789243390713854470279467598450343330192293641008656040456476984676282667630597023452649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-780140203989788826285660856688154512939071937291825687281132493394648701114234984878713260884247205660407059676770345923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH1) = N3.frac (-780140203989788826285660856688154512939071937291825687281132493394648701114234984878713260884247205660407059676770345923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-780140203989788826285660856688154512939071937291825687281132493394648701114234984878713260884247205660407059676770345923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH1)) = N3.frac (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082E2AtanDown ^ 2)) * q11EdgeS003G003082E2AtanH1)) = q11EdgeS003G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082E2AtanDown ^ 2) 0 5 q11EdgeS003G003082E2AtanH1 q11EdgeS003G003082E2AtanH0 q11EdgeS003G003082E2AtanH1_exact hBridge33
theorem q11EdgeS003G003082E2AtanP0_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9d5f4b45fee00f9 : q11EdgeS003G003082E2AtanP1 = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP1_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP1 = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9d5f4b45fee00f9
  have hBridge2 : q11EdgeS003G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP0 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2850022432462062646881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2850022432462062646881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP0 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 0 q11EdgeS003G003082E2AtanP0 q11EdgeS003G003082E2AtanP1 q11EdgeS003G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68b4e9db4d3b00ca : q11EdgeS003G003082E2AtanP2 = N3.frac (8122627865536972441413791558826675699028161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP2_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP2 = N3.frac (8122627865536972441413791558826675699028161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68b4e9db4d3b00ca
  have hBridge2 : q11EdgeS003G003082E2AtanP1 = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9d5f4b45fee00f9
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2850022432462062646881 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8122627865536972441413791558826675699028161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP1 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (8122627865536972441413791558826675699028161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8122627865536972441413791558826675699028161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8122627865536972441413791558826675699028161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP1 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 1 q11EdgeS003G003082E2AtanP1 q11EdgeS003G003082E2AtanP2 q11EdgeS003G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30228ee229605f1d : q11EdgeS003G003082E2AtanP3 = N3.frac (23149671627321814114574492583475082571669008241910704991017815841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP3_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP3 = N3.frac (23149671627321814114574492583475082571669008241910704991017815841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30228ee229605f1d
  have hBridge2 : q11EdgeS003G003082E2AtanP2 = N3.frac (8122627865536972441413791558826675699028161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_68b4e9db4d3b00ca
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8122627865536972441413791558826675699028161 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23149671627321814114574492583475082571669008241910704991017815841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP2 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (23149671627321814114574492583475082571669008241910704991017815841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23149671627321814114574492583475082571669008241910704991017815841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23149671627321814114574492583475082571669008241910704991017815841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP2 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 2 q11EdgeS003G003082E2AtanP2 q11EdgeS003G003082E2AtanP3 q11EdgeS003G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_62269cffaf66b832 : q11EdgeS003G003082E2AtanP4 = N3.frac (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP4_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP4 = N3.frac (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62269cffaf66b832
  have hBridge2 : q11EdgeS003G003082E2AtanP3 = N3.frac (23149671627321814114574492583475082571669008241910704991017815841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30228ee229605f1d
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23149671627321814114574492583475082571669008241910704991017815841 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP3 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP3 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 3 q11EdgeS003G003082E2AtanP3 q11EdgeS003G003082E2AtanP4 q11EdgeS003G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_03541f64cd1ed884 : q11EdgeS003G003082E2AtanP5 = N3.frac (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP5_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP5 = N3.frac (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03541f64cd1ed884
  have hBridge2 : q11EdgeS003G003082E2AtanP4 = N3.frac (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62269cffaf66b832
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65977083441997712856017826024892573284476921662813806095428598363493374629719871041921 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP4 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP4 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 4 q11EdgeS003G003082E2AtanP4 q11EdgeS003G003082E2AtanP5 q11EdgeS003G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9d59e8bd2d25a080 : q11EdgeS003G003082E2AtanP6 = N3.frac (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanP6_exact : (q11EdgeS003G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G003082E2AtanP6 = N3.frac (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d59e8bd2d25a080
  have hBridge2 : q11EdgeS003G003082E2AtanP5 = N3.frac (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03541f64cd1ed884
  have hBridge3 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53385601359 : Int) * (53385601359 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2850022432462062646881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082E2AtanDown ^ 2) = (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanDown) := pow_two q11EdgeS003G003082E2AtanDown
  have hBridge10 : (q11EdgeS003G003082E2AtanDown ^ 2) = N3.frac (2850022432462062646881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188036167838114798341043651603417022993344373130830761824348473024998237412060939988737359273064000570898401 : Int) * (2850022432462062646881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082E2AtanP5 * (q11EdgeS003G003082E2AtanDown ^ 2)) = N3.frac (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082E2AtanP5 * (q11EdgeS003G003082E2AtanDown ^ 2)) = q11EdgeS003G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082E2AtanDown ^ 2) 5 q11EdgeS003G003082E2AtanP5 q11EdgeS003G003082E2AtanP6 q11EdgeS003G003082E2AtanP5_exact hBridge19
def q11EdgeS003G003082E2AtanSeries : QI := ⟨((833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689 : Rat) / (5005 * 2 ^ 520)), ((833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G003082E2AtanShifted : QI := ⟨((839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857 : Rat) / (477313995361328125 * 2 ^ 520)), ((167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G003082E2AtanPositive : QI := ⟨((346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G003082E2AtanValue : QI := ⟨((1163979180179 : Rat) / 1099511627776), ((1163979180181 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4b1f60ad1fc7d63f : q11EdgeS003G003082E2AtanSeries.lo = N3.frac (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02fb0d817fc463c9 : q11EdgeS003G003082E2AtanSeries.hi = N3.frac (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanSeries_exact : atser q11EdgeS003G003082E2AtanRatio = q11EdgeS003G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082E2AtanRatio q11EdgeS003G003082E2AtanDown q11EdgeS003G003082E2AtanUp q11EdgeS003G003082E2AtanH0 q11EdgeS003G003082E2AtanP6 q11EdgeS003G003082E2AtanSeries
    q11EdgeS003G003082E2AtanDown_exact q11EdgeS003G003082E2AtanUp_exact q11EdgeS003G003082E2AtanH0_exact q11EdgeS003G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2AtanDown = N3.frac (53385601359) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082E2AtanUp = N3.frac (3336600085) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G003082E2AtanH0 = N3.frac (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9433c64076c6505e
  have hBridge7 : q11EdgeS003G003082E2AtanP6 = N3.frac (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9d59e8bd2d25a080
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (53385601359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53385601359 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (53385601359 : Int) * (993386062859470018191243220364471417103997658301959226752522719774754685775369624947534747751968817897162314149831014603837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (53032512347402182029170188786989061760263833231377892128082066065485519926821190618326431333287228719656371960520803542854949393814483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) = N3.frac (53032512347402182029170188786989061760263833231377892128082066065485519926821190618326431333287228719656371960520803542854949393814483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53385601359 : Int) * (535907296452828609283770080599529460781527719472203680690221750621208017224076620777883818689144497553563451393635442266190537281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) = N3.frac (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat)) = N3.frac (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((53032512347402182029170188786989061760263833231377892128082066065485519926821190618326431333287228719656371960520803542854949393814483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) - ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat))) = N3.frac (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((53032512347402182029170188786989061760263833231377892128082066065485519926821190618326431333287228719656371960520803542854949393814483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28609733293810142883173716031497779516258863422751447578580704347974921818539360253719922028155302087142889166012794710596507586821493764879 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (833460854925479632487594390058677598815903314092470801115311884200980843965104426519703434072551785094965035019077430088032968558896771147875652728769017989519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) + ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat))) = N3.frac (833460854925479632487594390058677598815903314092470801115311884200980843965104426519703434072551785094965035019077430088032968558896771147875652728769017989519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3336600085 : Int) * 1099511627776 - (53385601359 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G003082E2AtanUp - q11EdgeS003G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((833460854925479632487594390058677598815903314092470801115311884200980843965104426519703434072551785094965035019077430088032968558896771147875652728769017989519 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) + ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G003082E2AtanUp - q11EdgeS003G003082E2AtanDown)) = N3.frac (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082E2AtanSeries.lo = N3.frac (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1f60ad1fc7d63f
  have hBridge52 : q11EdgeS003G003082E2AtanSeries.hi = N3.frac (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02fb0d817fc463c9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) - ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat))) = q11EdgeS003G003082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanH0) + ((q11EdgeS003G003082E2AtanDown * q11EdgeS003G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G003082E2AtanUp - q11EdgeS003G003082E2AtanDown)) = q11EdgeS003G003082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f293c217827c16e : q11EdgeS003G003082E2AtanShifted.lo = N3.frac (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2922b992a03514a : q11EdgeS003G003082E2AtanShifted.hi = N3.frac (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanShifted_exact : atanS q11EdgeS003G003082E2AtanReduced = q11EdgeS003G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082E2AtanReduced q11EdgeS003G003082E2AtanRatio q11EdgeS003G003082E2AtanIndex q11EdgeS003G003082E2AtanSeries q11EdgeS003G003082E2AtanShifted
    q11EdgeS003G003082E2AtanIndex_exact q11EdgeS003G003082E2AtanRatio_exact q11EdgeS003G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G003082E2AtanSeries.lo = N3.frac (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1f60ad1fc7d63f
  have hBridge9 : q11EdgeS003G003082E2AtanSeries.hi = N3.frac (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02fb0d817fc463c9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (833460854925479610458099753824867578772141969839180573595987048682366208457962078579013633797244389730625073339494822988008310729044843988564810876218819032689 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G003082E2AtanSeries.lo) = N3.frac (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (833460854941103983981925931176742492951018111452742534819350064811030924548029412072496361001253917140797812334732363878295608706488488266150490596727000320399 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G003082E2AtanSeries.hi) = N3.frac (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G003082E2AtanShifted.lo = N3.frac (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f293c217827c16e
  have hBridge21 : q11EdgeS003G003082E2AtanShifted.hi = N3.frac (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2922b992a03514a
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G003082E2AtanSeries.lo) = q11EdgeS003G003082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G003082E2AtanSeries.hi) = q11EdgeS003G003082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G003082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_787852d3e6effe2a : q11EdgeS003G003082E2AtanPositive.lo = N3.frac (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_827f228e414cf975 : q11EdgeS003G003082E2AtanPositive.hi = N3.frac (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082E2AtanPositive_exact : atanP q11EdgeS003G003082E2AtanMagnitude = q11EdgeS003G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082E2AtanMagnitude q11EdgeS003G003082E2AtanReduced q11EdgeS003G003082E2AtanShifted q11EdgeS003G003082E2AtanPositive
    q11EdgeS003G003082E2AtanReduced_exact q11EdgeS003G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2AtanMagnitude = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (1 : Int) * 67989839512500000000 < (120934789149517834969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52944949637017834968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082E2AtanShifted.lo = N3.frac (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f293c217827c16e
  have hBridge24 : q11EdgeS003G003082E2AtanShifted.hi = N3.frac (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2922b992a03514a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (167818747062288337994079377883736427222352068453018126821032996414130787886053666726853703966683493694816322569524228488601794280883143813410380353579616747532539493663639059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082E2AtanShifted.hi) = N3.frac (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (839093735309951633594797473306130278641188981833108293507098673289290133861852026347043316412734355215661675285060790984066750526129278682680756758334878763597778329810493857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082E2AtanShifted.lo) = N3.frac (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082E2AtanPositive.lo = N3.frac (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787852d3e6effe2a
  have hBridge46 : q11EdgeS003G003082E2AtanPositive.hi = N3.frac (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_827f228e414cf975
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082E2AtanShifted.hi) = q11EdgeS003G003082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082E2AtanShifted.lo) = q11EdgeS003G003082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082E2AtanValue_exact : atanI q11EdgeS003G003082E2AtanArgument = q11EdgeS003G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082E2AtanArgument q11EdgeS003G003082E2AtanMagnitude q11EdgeS003G003082E2AtanPositive q11EdgeS003G003082E2AtanValue
    q11EdgeS003G003082E2AtanMagnitude_exact q11EdgeS003G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2AtanArgument = N3.frac (120934789149517834969) (67989839512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (67989839512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67989839512499999999 rfl
  have hInt7 : (0 : Int) * 67989839512500000000 ≤ (120934789149517834969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120934789149517834969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082E2AtanPositive.lo = N3.frac (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_787852d3e6effe2a
  have hBridge10 : q11EdgeS003G003082E2AtanPositive.hi = N3.frac (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_827f228e414cf975
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1163979180179 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7381479124636990162584036297285411480242423353317250227013295562248905054674671933928983866502159904169570036332934651321609952561704181070214683694488283786796942925758464 rfl
  have hInt13 : (346878430236833816005319924957716871820524216301024685576473277511927371095828592220004205982202891893776495785983618053847743840444236084525259023722937566767125389272938989 : Int) * 1099511627776 < ((1163979180179 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320284920725766811025736252355157263656643445455593535200264170384174087965433251009886352375320846226634187044835828456701037427681423663567970928002049316213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G003082E2AtanPositive.lo) = N3.frac (1163979180179) 1099511627776 := root129_rdn_cert (1163979180179 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1163979180181 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36909716391312219173852729291174299439820295645502481020277001326229176341726764822900119142788109629836427650180229822060085506956589915038321127043906289444454360204443647 rfl
  have hInt17 : (1734392151185659136410390700897396311602900449153416835358854843061223430683241205035906808157200270800897799898524016881451034007536839884698006312683971004016500725164809823 : Int) * 1099511627776 ≤ (1163979180181 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1601422282860706786767748713971039076244609048399051446116110328405885788758812849896176562066326921024182357755663585718053151394259049308152606931438781710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G003082E2AtanPositive.hi) = N3.frac (1163979180181) 1099511627776 := root129_rup_cert (1163979180181 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082E2AtanValue.lo = N3.frac (1163979180179) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082E2AtanValue.hi = N3.frac (1163979180181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1163979180179 : Int) * 1099511627776 = (1163979180179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082E2AtanPositive.lo) = q11EdgeS003G003082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1163979180181 : Int) * 1099511627776 = (1163979180181 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082E2AtanPositive.hi) = q11EdgeS003G003082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082E2 : EV := ⟨⟨((-129233432485 : Rat) / 274877906944), ((-32308358121 : Rat) / 68719476736)⟩, ⟨((-1805427391051 : Rat) / 2199023255552), ((-902713695519 : Rat) / 1099511627776)⟩, ⟨((1163979180179 : Rat) / 1099511627776), ((1163979180181 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082E2AtU_exact : edge q11EdgeS003G003082E2U q11EdgeS003G003082Y = q11EdgeS003G003082E2 := by
  refine q11Edge082_exact q11EdgeS003G003082E2U q11EdgeS003G003082Y q11EdgeS003G003082E2LogArgument q11EdgeS003G003082E2AtanArgument q11EdgeS003G003082E2LogValue q11EdgeS003G003082E2AtanValue q11EdgeS003G003082E2
    q11EdgeS003G003082E2LogArgument_exact q11EdgeS003G003082E2AtanArgument_exact q11EdgeS003G003082E2LogValue_exact q11EdgeS003G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082E2U = N3.frac (120934789149517834969) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (120934789149517834969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120934789149517834969 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082E2LogValue.lo = N3.frac (-1805427391051) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G003082E2LogValue.hi = N3.frac (-902713695519) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1805427391051 : Int) * (2199023255552 : Int) = (-1805427391051 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) = N3.frac (-1805427391051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-902713695519 : Int) * (1099511627776 : Int) = (-902713695519 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) = N3.frac (-902713695519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082E2AtanValue.lo = N3.frac (1163979180179) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082E2AtanValue.hi = N3.frac (1163979180181) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1805427391051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4004450646603 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4004450646603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (120934789149517834969 : Int) * (-4004450646603 : Int) * (693397697185149569926231490560000 : Int) = (-484277394606584162687292694460307 : Int) * 315320765905721405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (-484277394606584162687292694460307) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1163979180179 : Int) * (2166867803703592406019473408 : Int) = (494617235351634568892109375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.lo) = N3.frac (494617235351634568892109375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (693397697185149569926231490560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-484277394606584162687292694460307 : Int) * 2166867803703592406019473408 + (494617235351634568892109375 : Int) * 693397697185149569926231490560000) * (693397697185149569926231490560000 : Int) = (-325999879294061100641817694460307 : Int) * 693397697185149569926231490560000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.lo)) = N3.frac (-325999879294061100641817694460307) (693397697185149569926231490560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-902713695519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2002225323295 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2002225323295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (120934789149517834969 : Int) * (-2002225323295 : Int) * (69339769718514956992623149056000 : Int) = (-48427739460501201042834896260571 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (-48427739460501201042834896260571) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1163979180181 : Int) * (2166867803703592406019473408 : Int) = (494617235352484441886015625 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.hi) = N3.frac (494617235352484441886015625) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69339769718514956992623149056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48427739460501201042834896260571 : Int) * 2166867803703592406019473408 + (494617235352484441886015625 : Int) * 69339769718514956992623149056000) * (69339769718514956992623149056000 : Int) = (-32599987929221698902482396260571 : Int) * 69339769718514956992623149056000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.hi)) = N3.frac (-32599987929221698902482396260571) (69339769718514956992623149056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (693397697185149569926231490560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-516933729940 : Int) * 693397697185149569926231490560000 ≤ (-325999879294061100641817694460307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333367422466563491575131975712768 rfl
  have hInt80 : (-325999879294061100641817694460307 : Int) * 1099511627776 < ((-516933729940 : Int)+1) * 693397697185149569926231490560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360030274718586078351099514847231 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.lo))) = N3.frac (-516933729940) 1099511627776 := root129_rdn_cert (-516933729940 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69339769718514956992623149056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-516933729936 : Int)-1) * 69339769718514956992623149056000 < (-32599987929221698902482396260571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28079649671252435683324832251903 rfl
  have hInt84 : (-32599987929221698902482396260571 : Int) * 1099511627776 ≤ (-516933729936 : Int) * 69339769718514956992623149056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41260120047262521309298316804096 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.hi))) = N3.frac (-516933729936) 1099511627776 := root129_rup_cert (-516933729936 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082E2.g.lo = N3.frac (-129233432485) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-516933729940 : Int) * 274877906944 = (-129233432485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.lo))) = q11EdgeS003G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082E2.g.hi = N3.frac (-32308358121) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-516933729936 : Int) * 68719476736 = (-32308358121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082E2AtanValue.hi))) = q11EdgeS003G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082E2.l.lo = N3.frac (-1805427391051) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1805427391051 : Int) * 2199023255552 = (-1805427391051 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.lo) = q11EdgeS003G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082E2.l.hi = N3.frac (-902713695519) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-902713695519 : Int) * 1099511627776 = (-902713695519 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082E2LogValue.hi) = q11EdgeS003G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082E2.a.lo = N3.frac (1163979180179) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1163979180179 : Int) * 1099511627776 = (1163979180179 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082E2AtanValue.lo = q11EdgeS003G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082E2.a.hi = N3.frac (1163979180181) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1163979180181 : Int) * 1099511627776 = (1163979180181 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082E2AtanValue.hi = q11EdgeS003G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082E2_exact : edge (q11EdgeS003G003082X - 2) q11EdgeS003G003082Y = q11EdgeS003G003082E2 := by
  rw [q11EdgeS003G003082E2U_exact]
  exact q11EdgeS003G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
