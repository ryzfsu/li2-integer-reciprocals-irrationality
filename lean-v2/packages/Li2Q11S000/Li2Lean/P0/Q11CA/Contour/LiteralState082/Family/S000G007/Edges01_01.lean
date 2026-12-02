/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082P01U : Rat := ((5078456551316498228647 : Rat) / 2500082727881762702500)
def q11EdgeS000G007082P01LogArgument : Rat := ((25791805526821340076855302161730688691450609 : Rat) / 6250413646252715933443684898520103506250000)
def q11EdgeS000G007082P01AtanArgument : Rat := ((5078456551316498228647 : Rat) / 32933010975000000000)
theorem q11EdgeS000G007082P01U_exact : q11EdgeS000G007082X - pinnedEdge 1 = q11EdgeS000G007082P01U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (12 : Int) * 5000165455763525405000) * (2500082727881762702500 : Int) = (5078456551316498228647 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 1) = N3.frac (5078456551316498228647) (2500082727881762702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P01U = N3.frac (5078456551316498228647) (2500082727881762702500) := rfl
  have hInt9 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078456551316498228647 : Int) * 2500082727881762702500 = (5078456551316498228647 : Int) * 2500082727881762702500 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 1) = q11EdgeS000G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P01LogArgument_exact : q11EdgeS000G007082P01U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P01LogArgument := by
  have hBridge1 : q11EdgeS000G007082P01U = N3.frac (5078456551316498228647) (2500082727881762702500) := rfl
  have hInt2 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078456551316498228647 : Int) * (5078456551316498228647 : Int) * (6250413646252715933443684898520103506250000 : Int) = (25790720943609460606404677161730688691450609 : Int) * 2500082727881762702500 * 2500082727881762702500 := rfl
  have hBridge6 : (q11EdgeS000G007082P01U * q11EdgeS000G007082P01U) = N3.frac (25790720943609460606404677161730688691450609) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01U ^ 2) = (q11EdgeS000G007082P01U * q11EdgeS000G007082P01U) := pow_two q11EdgeS000G007082P01U
  have hBridge8 : (q11EdgeS000G007082P01U ^ 2) = N3.frac (25790720943609460606404677161730688691450609) (6250413646252715933443684898520103506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25790720943609460606404677161730688691450609 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 6250413646252715933443684898520103506250000) * (6250413646252715933443684898520103506250000 : Int) = (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P01U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P01LogArgument = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := rfl
  have hInt23 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 = (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 := rfl
  have hBridge26 : ((q11EdgeS000G007082P01U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P01AtanArgument_exact : q11EdgeS000G007082P01U / q11EdgeS000G007082Y = q11EdgeS000G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P01U = N3.frac (5078456551316498228647) (2500082727881762702500) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078456551316498228647 : Int) * 1000033091152705081 * (32933010975000000000 : Int) = (5078456551316498228647 : Int) * 2500082727881762702500 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P01U / q11EdgeS000G007082Y) = N3.frac (5078456551316498228647) (32933010975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P01AtanArgument = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hInt10 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078456551316498228647 : Int) * 32933010975000000000 = (5078456551316498228647 : Int) * 32933010975000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P01U / q11EdgeS000G007082Y) = q11EdgeS000G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P01LogK : Int := 2
def q11EdgeS000G007082P01LogDown : Rat := ((1134260533903 : Rat) / 1099511627776)
def q11EdgeS000G007082P01LogUp : Rat := ((70891283369 : Rat) / 68719476736)
def q11EdgeS000G007082P01LogY : Rat := ((34748906127 : Rat) / 2233772161679)
theorem q11EdgeS000G007082P01LogK_exact : logRed q11EdgeS000G007082P01LogArgument = q11EdgeS000G007082P01LogK := by
  have hBridge1 : q11EdgeS000G007082P01LogArgument = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := rfl
  have hInt2 : (6250413646252715933443684898520103506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1315203607855082748045333346724255130186289 : Int) * 25791805526821340076855302161730688691450609 + (-5427076926710104787387175404450748720713730 : Int) * 6250413646252715933443684898520103506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P01LogArgument.num = (25791805526821340076855302161730688691450609 : Int) ∧ q11EdgeS000G007082P01LogArgument.den = (6250413646252715933443684898520103506250000 : Nat) := N3.canonical hInt2 (1315203607855082748045333346724255130186289) (-5427076926710104787387175404450748720713730) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25791805526821340076855302161730688691450609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25791805526821340076855302161730688691450609 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25791805526821340076855302161730688691450609 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250413646252715933443684898520103506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250413646252715933443684898520103506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250413646252715933443684898520103506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25791805526821340076855302161730688691450609 : Int) * 1 * (25001654585010863733774739594080414025000000 : Int) = (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P01LogArgument / pow2z (2 : Int)) = N3.frac (25791805526821340076855302161730688691450609) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25791805526821340076855302161730688691450609 : Int) * 3 ≤ (4 : Int) * 25001654585010863733774739594080414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22631201759579434704533051891129590025648173 rfl
  have hBridge42 : (q11EdgeS000G007082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt45 : (2 : Int) * 25001654585010863733774739594080414025000000 ≤ (25791805526821340076855302161730688691450609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27372107410442292763016427297031238024351827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25791805526821340076855302161730688691450609 : Int) - (Nat.log2 6250413646252715933443684898520103506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G007082P01LogDown_exact : rdn (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK) = q11EdgeS000G007082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogArgument = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := rfl
  have hInt10 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791805526821340076855302161730688691450609 : Int) * 1 * (25001654585010863733774739594080414025000000 : Int) = (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK) = N3.frac (25791805526821340076855302161730688691450609) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001654585010863733774739594080414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134260533903 : Int) * 25001654585010863733774739594080414025000000 ≤ (25791805526821340076855302161730688691450609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24554655310322037544397226158585326721515584 rfl
  have hInt18 : (25791805526821340076855302161730688691450609 : Int) * 1099511627776 < ((1134260533903 : Int)+1) * 25001654585010863733774739594080414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 446999274688826189377513435495087303484415 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK)) = N3.frac (1134260533903) 1099511627776 := root129_rdn_cert (1134260533903 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P01LogDown = N3.frac (1134260533903) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134260533903 : Int) * 1099511627776 = (1134260533903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK)) = q11EdgeS000G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P01LogUp_exact : rup (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK) = q11EdgeS000G007082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogArgument = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := rfl
  have hInt10 : (6250413646252715933443684898520103506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791805526821340076855302161730688691450609 : Int) * 1 * (25001654585010863733774739594080414025000000 : Int) = (25791805526821340076855302161730688691450609 : Int) * 6250413646252715933443684898520103506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK) = N3.frac (25791805526821340076855302161730688691450609) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001654585010863733774739594080414025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134260533904 : Int)-1) * 25001654585010863733774739594080414025000000 < (25791805526821340076855302161730688691450609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24554655310322037544397226158585326721515583 rfl
  have hInt18 : (25791805526821340076855302161730688691450609 : Int) * 1099511627776 ≤ (1134260533904 : Int) * 25001654585010863733774739594080414025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446999274688826189377513435495087303484416 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK)) = N3.frac (1134260533904) 1099511627776 := root129_rup_cert (1134260533904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P01LogUp = N3.frac (70891283369) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134260533904 : Int) * 68719476736 = (70891283369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P01LogArgument / pow2z q11EdgeS000G007082P01LogK)) = q11EdgeS000G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P01LogY_exact : logCoordinate q11EdgeS000G007082P01LogDown = q11EdgeS000G007082P01LogY := by
  have hBridge1 : q11EdgeS000G007082P01LogDown = N3.frac (1134260533903) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134260533903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34748906127 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P01LogDown - (1 : Rat)) = N3.frac (34748906127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134260533903 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233772161679 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P01LogDown + (1 : Rat)) = N3.frac (2233772161679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34748906127 : Int) * 1099511627776 * (2233772161679 : Int) = (34748906127 : Int) * 1099511627776 * (2233772161679 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P01LogDown - (1 : Rat)) / (q11EdgeS000G007082P01LogDown + (1 : Rat))) = N3.frac (34748906127) (2233772161679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P01LogDown = ((q11EdgeS000G007082P01LogDown - (1 : Rat)) / (q11EdgeS000G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P01LogDown = N3.frac (34748906127) (2233772161679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt23 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34748906127 : Int) * 2233772161679 = (34748906127 : Int) * 2233772161679 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P01LogDown = q11EdgeS000G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P01LogH0 : Rat := ((1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812 : Rat) / 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385)
def q11EdgeS000G007082P01LogH1 : Rat := ((238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289 : Rat) / 715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955)
def q11EdgeS000G007082P01LogH2 : Rat := ((9567512699592231265328123937782271719594912799151258815346057714122448388192 : Rat) / 47829294512719064570480270547396422229913571107945010831672062788875975479585)
def q11EdgeS000G007082P01LogH3 : Rat := ((273923903892593300366483123530995674680689775467895 : Rat) / 1917106422779398281634699795610246671437557326215437)
def q11EdgeS000G007082P01LogH4 : Rat := ((54897986151506005200350612 : Rat) / 493984068958915179093805059)
def q11EdgeS000G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P01LogP1 : Rat := ((1207486477023058140129 : Rat) / 4989738070292072516099041)
def q11EdgeS000G007082P01LogP2 : Rat := ((1458023592193556313781608748892208600136641 : Rat) / 24897486010122055605645451891042164564124121119681)
def q11EdgeS000G007082P01LogP3 : Rat := ((1760543770754301327729448267566259643763103279122006596725366689 : Rat) / 124231933799270297585663040382847849947827457423233794367979383867210325921)
def q11EdgeS000G007082P01LogP4 : Rat := ((2125832795393001807785744629801612592868183701752466654940567388028720550643870762881 : Rat) / 619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761)
def q11EdgeS000G007082P01LogP5 : Rat := ((2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649 : Rat) / 3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201)
def q11EdgeS000G007082P01LogP6 : Rat := ((3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721 : Rat) / 15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241)
theorem q11EdgeS000G007082P01LogH6_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 6 0 = q11EdgeS000G007082P01LogH6 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P01LogH5_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 5 1 = q11EdgeS000G007082P01LogH5 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989738070292072516099041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH6)) = q11EdgeS000G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 5 0 q11EdgeS000G007082P01LogH6 q11EdgeS000G007082P01LogH5 q11EdgeS000G007082P01LogH6_exact hBridge32
theorem q11EdgeS000G007082P01LogH4_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 4 2 = q11EdgeS000G007082P01LogH4 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH4 = N3.frac (54897986151506005200350612) (493984068958915179093805059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54887118773212797677089451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (1 : Int) * (54887118773212797677089451 : Int) = (1207486477023058140129 : Int) * 4989738070292072516099041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH5) = N3.frac (1207486477023058140129) (54887118773212797677089451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54887118773212797677089451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493984068958915179093805059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54887118773212797677089451 + (1207486477023058140129 : Int) * 9) * (493984068958915179093805059 : Int) = (54897986151506005200350612 : Int) * 9 * 54887118773212797677089451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH5)) = N3.frac (54897986151506005200350612) (493984068958915179093805059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493984068958915179093805059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493984068958915179093805059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54897986151506005200350612 : Int) * 493984068958915179093805059 = (54897986151506005200350612 : Int) * 493984068958915179093805059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH5)) = q11EdgeS000G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 4 1 q11EdgeS000G007082P01LogH5 q11EdgeS000G007082P01LogH4 q11EdgeS000G007082P01LogH5_exact hBridge32
theorem q11EdgeS000G007082P01LogH3_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 3 3 = q11EdgeS000G007082P01LogH3 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH3 = N3.frac (273923903892593300366483123530995674680689775467895) (1917106422779398281634699795610246671437557326215437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH4 = N3.frac (54897986151506005200350612) (493984068958915179093805059) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493984068958915179093805059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273872346111342611662099970801463810205365332316491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (54897986151506005200350612 : Int) * (273872346111342611662099970801463810205365332316491 : Int) = (7365397321526957769021818504552067903491878772 : Int) * 4989738070292072516099041 * 493984068958915179093805059 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH4) = N3.frac (7365397321526957769021818504552067903491878772) (273872346111342611662099970801463810205365332316491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273872346111342611662099970801463810205365332316491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1917106422779398281634699795610246671437557326215437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273872346111342611662099970801463810205365332316491 + (7365397321526957769021818504552067903491878772 : Int) * 7) * (1917106422779398281634699795610246671437557326215437 : Int) = (273923903892593300366483123530995674680689775467895 : Int) * 7 * 273872346111342611662099970801463810205365332316491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH4)) = N3.frac (273923903892593300366483123530995674680689775467895) (1917106422779398281634699795610246671437557326215437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1917106422779398281634699795610246671437557326215437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1917106422779398281634699795610246671437557326215437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273923903892593300366483123530995674680689775467895 : Int) * 1917106422779398281634699795610246671437557326215437 = (273923903892593300366483123530995674680689775467895 : Int) * 1917106422779398281634699795610246671437557326215437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH4)) = q11EdgeS000G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 3 2 q11EdgeS000G007082P01LogH4 q11EdgeS000G007082P01LogH3 q11EdgeS000G007082P01LogH4_exact hBridge32
theorem q11EdgeS000G007082P01LogH2_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 2 4 = q11EdgeS000G007082P01LogH2 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH2 = N3.frac (9567512699592231265328123937782271719594912799151258815346057714122448388192) (47829294512719064570480270547396422229913571107945010831672062788875975479585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH3 = N3.frac (273923903892593300366483123530995674680689775467895) (1917106422779398281634699795610246671437557326215437) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1917106422779398281634699795610246671437557326215437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9565858902543812914096054109479284445982714221589002166334412557775195095917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (273923903892593300366483123530995674680689775467895 : Int) * (9565858902543812914096054109479284445982714221589002166334412557775195095917 : Int) = (330759409683670246413965660597454722439715512451329802329031269450658455 : Int) * 4989738070292072516099041 * 1917106422779398281634699795610246671437557326215437 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH3) = N3.frac (330759409683670246413965660597454722439715512451329802329031269450658455) (9565858902543812914096054109479284445982714221589002166334412557775195095917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9565858902543812914096054109479284445982714221589002166334412557775195095917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47829294512719064570480270547396422229913571107945010831672062788875975479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9565858902543812914096054109479284445982714221589002166334412557775195095917 + (330759409683670246413965660597454722439715512451329802329031269450658455 : Int) * 5) * (47829294512719064570480270547396422229913571107945010831672062788875975479585 : Int) = (9567512699592231265328123937782271719594912799151258815346057714122448388192 : Int) * 5 * 9565858902543812914096054109479284445982714221589002166334412557775195095917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH3)) = N3.frac (9567512699592231265328123937782271719594912799151258815346057714122448388192) (47829294512719064570480270547396422229913571107945010831672062788875975479585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47829294512719064570480270547396422229913571107945010831672062788875975479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47829294512719064570480270547396422229913571107945010831672062788875975479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9567512699592231265328123937782271719594912799151258815346057714122448388192 : Int) * 47829294512719064570480270547396422229913571107945010831672062788875975479585 = (9567512699592231265328123937782271719594912799151258815346057714122448388192 : Int) * 47829294512719064570480270547396422229913571107945010831672062788875975479585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH3)) = q11EdgeS000G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 2 3 q11EdgeS000G007082P01LogH3 q11EdgeS000G007082P01LogH2 q11EdgeS000G007082P01LogH3_exact hBridge32
theorem q11EdgeS000G007082P01LogH1_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 1 5 = q11EdgeS000G007082P01LogH1 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH1 = N3.frac (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289) (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH2 = N3.frac (9567512699592231265328123937782271719594912799151258815346057714122448388192) (47829294512719064570480270547396422229913571107945010831672062788875975479585) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47829294512719064570480270547396422229913571107945010831672062788875975479585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (9567512699592231265328123937782271719594912799151258815346057714122448388192 : Int) * (238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985 : Int) = (11552642203503991715653493372327793332672456021771735391495770123095384285272243316783501324956768 : Int) * 4989738070292072516099041 * 47829294512719064570480270547396422229913571107945010831672062788875975479585 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH2) = N3.frac (11552642203503991715653493372327793332672456021771735391495770123095384285272243316783501324956768) (238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985 + (11552642203503991715653493372327793332672456021771735391495770123095384285272243316783501324956768 : Int) * 3) * (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 : Int) = (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289 : Int) * 3 * 238655651705326038093685516482344508203657745332339176243471730352440521042308398041899763073333577985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH2)) = N3.frac (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289) (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289 : Int) * 715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 = (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289 : Int) * 715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH2)) = q11EdgeS000G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 1 4 q11EdgeS000G007082P01LogH2 q11EdgeS000G007082P01LogH1 q11EdgeS000G007082P01LogH2_exact hBridge32
theorem q11EdgeS000G007082P01LogH0_exact : hsum (q11EdgeS000G007082P01LogY ^ 2) 0 6 = q11EdgeS000G007082P01LogH0 := by
  have hBridge1 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt2 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge6 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge8 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P01LogH0 = N3.frac (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812) (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P01LogH1 = N3.frac (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289) (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955) := rfl
  have hInt19 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1207486477023058140129 : Int) * (238690309631936550068832476962461491583655762700404491449646217662809807195164214771850113577308448289 : Int) * (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) = (96071773692336662045692075498570083856580083009853904852651410823622770948493997512504740443629872350090477176101104096427 : Int) * 4989738070292072516099041 * 715966955115978114281056549447033524610973235997017528730415191057321563126925194125699289220000733955 := rfl
  have hBridge23 : ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH1) = N3.frac (96071773692336662045692075498570083856580083009853904852651410823622770948493997512504740443629872350090477176101104096427) (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 + (96071773692336662045692075498570083856580083009853904852651410823622770948493997512504740443629872350090477176101104096427 : Int) * 1) * (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) = (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812 : Int) * 1 * 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH1)) = N3.frac (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812) (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812 : Int) * 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 = (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812 : Int) * 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P01LogY ^ 2) * q11EdgeS000G007082P01LogH1)) = q11EdgeS000G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 0 5 q11EdgeS000G007082P01LogH1 q11EdgeS000G007082P01LogH0 q11EdgeS000G007082P01LogH1_exact hBridge32
theorem q11EdgeS000G007082P01LogP0_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P01LogP0 := by
  have hBridge1 : q11EdgeS000G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P01LogP1_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P01LogP1 := by
  have hBridge1 : q11EdgeS000G007082P01LogP1 = N3.frac (1207486477023058140129) (4989738070292072516099041) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1207486477023058140129 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 1 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP0 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1207486477023058140129 : Int) * 4989738070292072516099041 = (1207486477023058140129 : Int) * 4989738070292072516099041 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP0 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 0 q11EdgeS000G007082P01LogP0 q11EdgeS000G007082P01LogP1 q11EdgeS000G007082P01LogP0_exact hBridge19
theorem q11EdgeS000G007082P01LogP2_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P01LogP2 := by
  have hBridge1 : q11EdgeS000G007082P01LogP2 = N3.frac (1458023592193556313781608748892208600136641) (24897486010122055605645451891042164564124121119681) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP1 = N3.frac (1207486477023058140129) (4989738070292072516099041) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24897486010122055605645451891042164564124121119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207486477023058140129 : Int) * (1207486477023058140129 : Int) * (24897486010122055605645451891042164564124121119681 : Int) = (1458023592193556313781608748892208600136641 : Int) * 4989738070292072516099041 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP1 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (1458023592193556313781608748892208600136641) (24897486010122055605645451891042164564124121119681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24897486010122055605645451891042164564124121119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24897486010122055605645451891042164564124121119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1458023592193556313781608748892208600136641 : Int) * 24897486010122055605645451891042164564124121119681 = (1458023592193556313781608748892208600136641 : Int) * 24897486010122055605645451891042164564124121119681 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP1 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 1 q11EdgeS000G007082P01LogP1 q11EdgeS000G007082P01LogP2 q11EdgeS000G007082P01LogP1_exact hBridge19
theorem q11EdgeS000G007082P01LogP3_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P01LogP3 := by
  have hBridge1 : q11EdgeS000G007082P01LogP3 = N3.frac (1760543770754301327729448267566259643763103279122006596725366689) (124231933799270297585663040382847849947827457423233794367979383867210325921) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP2 = N3.frac (1458023592193556313781608748892208600136641) (24897486010122055605645451891042164564124121119681) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (24897486010122055605645451891042164564124121119681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124231933799270297585663040382847849947827457423233794367979383867210325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1458023592193556313781608748892208600136641 : Int) * (1207486477023058140129 : Int) * (124231933799270297585663040382847849947827457423233794367979383867210325921 : Int) = (1760543770754301327729448267566259643763103279122006596725366689 : Int) * 24897486010122055605645451891042164564124121119681 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP2 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (1760543770754301327729448267566259643763103279122006596725366689) (124231933799270297585663040382847849947827457423233794367979383867210325921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124231933799270297585663040382847849947827457423233794367979383867210325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124231933799270297585663040382847849947827457423233794367979383867210325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1760543770754301327729448267566259643763103279122006596725366689 : Int) * 124231933799270297585663040382847849947827457423233794367979383867210325921 = (1760543770754301327729448267566259643763103279122006596725366689 : Int) * 124231933799270297585663040382847849947827457423233794367979383867210325921 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP2 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 2 q11EdgeS000G007082P01LogP2 q11EdgeS000G007082P01LogP3 q11EdgeS000G007082P01LogP2_exact hBridge19
theorem q11EdgeS000G007082P01LogP4_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P01LogP4 := by
  have hBridge1 : q11EdgeS000G007082P01LogP4 = N3.frac (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881) (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP3 = N3.frac (1760543770754301327729448267566259643763103279122006596725366689) (124231933799270297585663040382847849947827457423233794367979383867210325921) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (124231933799270297585663040382847849947827457423233794367979383867210325921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1760543770754301327729448267566259643763103279122006596725366689 : Int) * (1207486477023058140129 : Int) * (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 : Int) = (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881 : Int) * 124231933799270297585663040382847849947827457423233794367979383867210325921 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP3 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881) (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881 : Int) * 619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 = (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881 : Int) * 619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP3 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 3 q11EdgeS000G007082P01LogP3 q11EdgeS000G007082P01LogP4 q11EdgeS000G007082P01LogP3_exact hBridge19
theorem q11EdgeS000G007082P01LogP5_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P01LogP5 := by
  have hBridge1 : q11EdgeS000G007082P01LogP5 = N3.frac (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649) (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP4 = N3.frac (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881) (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2125832795393001807785744629801612592868183701752466654940567388028720550643870762881 : Int) * (1207486477023058140129 : Int) * (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 : Int) = (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649 : Int) * 619884809624223475568014328525570151178331806058023834398627871045300054655346488420518865125541761 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP4 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649) (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649 : Int) * 3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 = (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649 : Int) * 3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP4 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 4 q11EdgeS000G007082P01LogP4 q11EdgeS000G007082P01LogP5 q11EdgeS000G007082P01LogP4_exact hBridge19
theorem q11EdgeS000G007082P01LogP6_exact : (q11EdgeS000G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P01LogP6 := by
  have hBridge1 : q11EdgeS000G007082P01LogP6 = N3.frac (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721) (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241) := rfl
  have hBridge2 : q11EdgeS000G007082P01LogP5 = N3.frac (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649) (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201) := rfl
  have hBridge3 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hInt4 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge8 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge10 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge9.trans hBridge8
  have hInt11 : (3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2566914352849175333824835575170692421563813276054430293054882678752911245514401344647809473462476229751649 : Int) * (1207486477023058140129 : Int) * (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 : Int) = (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721 : Int) * 3093062833777741586267957945834931543090423123280234884087253267622351705113461942226999274907977036758879516919239457551201 * 4989738070292072516099041 := rfl
  have hBridge15 : (q11EdgeS000G007082P01LogP5 * (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721) (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721 : Int) * 15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 = (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721 : Int) * 15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 := rfl
  have hBridge19 : (q11EdgeS000G007082P01LogP5 * (q11EdgeS000G007082P01LogY ^ 2)) = q11EdgeS000G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01LogY ^ 2) 5 q11EdgeS000G007082P01LogP5 q11EdgeS000G007082P01LogP6 q11EdgeS000G007082P01LogP5_exact hBridge19
def q11EdgeS000G007082P01LogPositive : QI := ⟨((1558457876131 : Rat) / 1099511627776), ((1558457876133 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P01LogPositive_exact : logPos q11EdgeS000G007082P01LogArgument q11EdgeS000G007082P01LogK = q11EdgeS000G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P01LogArgument q11EdgeS000G007082P01LogK q11EdgeS000G007082P01LogDown q11EdgeS000G007082P01LogUp q11EdgeS000G007082P01LogY q11EdgeS000G007082P01LogH0 q11EdgeS000G007082P01LogP6 q11EdgeS000G007082P01LogPositive
    q11EdgeS000G007082P01LogDown_exact q11EdgeS000G007082P01LogUp_exact q11EdgeS000G007082P01LogY_exact q11EdgeS000G007082P01LogH0_exact q11EdgeS000G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01LogDown = N3.frac (1134260533903) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P01LogUp = N3.frac (70891283369) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G007082P01LogY = N3.frac (34748906127) (2233772161679) := rfl
  have hBridge7 : q11EdgeS000G007082P01LogH0 = N3.frac (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812) (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385) := rfl
  have hBridge8 : q11EdgeS000G007082P01LogP6 = N3.frac (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721) (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134260533903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134260533902 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233772161679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233772161678 rfl
  have hInt15 : (0 : Int) * 2233772161679 ≤ (34748906127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34748906127 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34748906127 : Int) * (1190925262778122847375209501221947214173669482545900284278445159445429029239631341754907225580014789024518704491083292261308812 : Int) * (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) = (41383350160549798052715103304919935537470004724112153947094304775086760716288687682728326623273947031084710363716306631326325462345891124 : Int) * 2233772161679 * 1190829191004430510713163809146448644089812902462890430373592508034605406468682847757394720839571159152168614013907191157212385 := rfl
  have hBridge21 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0) = N3.frac (41383350160549798052715103304919935537470004724112153947094304775086760716288687682728326623273947031084710363716306631326325462345891124) (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41383350160549798052715103304919935537470004724112153947094304775086760716288687682728326623273947031084710363716306631326325462345891124 : Int) * (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) = (82766700321099596105430206609839871074940009448224307894188609550173521432577375365456653246547894062169420727432613262652650924691782248 : Int) * 1 * 2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) = N3.frac (82766700321099596105430206609839871074940009448224307894188609550173521432577375365456653246547894062169420727432613262652650924691782248) (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34475086561436118853915086600412188137962847675004368529172091942680394416737128729292789713652315868446270721750505702064262705444135153985318702793742483106639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34748906127 : Int) * (3099514368741773907042587279016551477997357862339169242637771467344197573634206050878617255770865629351052719679518121510822721 : Int) * (34475086561436118853915086600412188137962847675004368529172091942680394416737128729292789713652315868446270721750505702064262705444135153985318702793742483106639 : Int) = (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 2233772161679 * 15433573375506277755937313789510850688269894710031311031752459803406276854492621973854163094033357472574223292897689616334479627330722870007044498241 := rfl
  have hBridge31 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) = N3.frac (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567) (34475086561436118853915086600412188137962847675004368529172091942680394416737128729292789713652315868446270721750505702064262705444135153985318702793742483106639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233772161679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34748906127 : Int) * (34748906127 : Int) * (4989738070292072516099041 : Int) = (1207486477023058140129 : Int) * 2233772161679 * 2233772161679 := rfl
  have hBridge36 : (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) = N3.frac (1207486477023058140129) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082P01LogY ^ 2) = (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogY) := pow_two q11EdgeS000G007082P01LogY
  have hBridge38 : (q11EdgeS000G007082P01LogY ^ 2) = N3.frac (1207486477023058140129) (4989738070292072516099041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989738070292072516099041 - (1207486477023058140129 : Int) * 1) * (4989738070292072516099041 : Int) = (4988530583815049457958912 : Int) * 1 * 4989738070292072516099041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2)) = N3.frac (4988530583815049457958912) (4989738070292072516099041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34475086561436118853915086600412188137962847675004368529172091942680394416737128729292789713652315868446270721750505702064262705444135153985318702793742483106639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989738070292072516099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34466743798703746254066393775355491074631305367546989691831188328445865806027999029121263606379640763438671820948735130429447727974985709048173678753752545230848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988530583815049457958912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 4989738070292072516099041 * (34466743798703746254066393775355491074631305367546989691831188328445865806027999029121263606379640763438671820948735130429447727974985709048173678753752545230848 : Int) = (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 34475086561436118853915086600412188137962847675004368529172091942680394416737128729292789713652315868446270721750505702064262705444135153985318702793742483106639 * (4988530583815049457958912 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))) = N3.frac (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567) (34466743798703746254066393775355491074631305367546989691831188328445865806027999029121263606379640763438671820948735130429447727974985709048173678753752545230848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34466743798703746254066393775355491074631305367546989691831188328445865806027999029121263606379640763438671820948735130429447727974985709048173678753752545230848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * (17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 : Int) = (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 1 * 34466743798703746254066393775355491074631305367546989691831188328445865806027999029121263606379640763438671820948735130429447727974985709048173678753752545230848 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2)))) = N3.frac (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567) (17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G007082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G007082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G007082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((70891283369 : Int) * 1099511627776 - (1134260533903 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134260533903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134260533903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134260533903 : Int) = (1 : Int) * 1099511627776 * (1134260533903 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) / q11EdgeS000G007082P01LogDown) = N3.frac (1) (1134260533903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((82766700321099596105430206609839871074940009448224307894188609550173521432577375365456653246547894062169420727432613262652650924691782248 : Int) * 17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 - (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415) * (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) = (29491729705232872113897377070506829325340854556789802753321875998431486139643264247697019913594550884593114043728788437638446854710486786404324548808559178363399 : Int) * 2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 * 17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) = N3.frac (29491729705232872113897377070506829325340854556789802753321875998431486139643264247697019913594550884593114043728788437638446854710486786404324548808559178363399) (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((29491729705232872113897377070506829325340854556789802753321875998431486139643264247697019913594550884593114043728788437638446854710486786404324548808559178363399 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) * (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Int) = (128123347806804115409477229276220119708515808080401946808027094493285029430403397333525586804818089107506643155920672559988056914669082127161750264980533817509121107614308920663 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogK : Rat) * L2.lo)) = N3.frac (128123347806804115409477229276220119708515808080401946808027094493285029430403397333525586804818089107506643155920672559988056914669082127161750264980533817509121107614308920663) (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((82766700321099596105430206609839871074940009448224307894188609550173521432577375365456653246547894062169420727432613262652650924691782248 : Int) * 17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 + (107704733838695564599280889549750504188193294312449180647585606583222567484356196298156456892344158775850506884771620728974958146567711567 : Int) * 2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415) * (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) = (29491729705232872113909224591229085837446775454640275308782577260805855549514498664421174396017830066185911253986946295103790410467811664684511794204681626635769 : Int) * 2660041096180421523182085889878292379594459874557195939734142376229539694545330134650905262927071617942683429826542839360129382773161194415 * 17233371899351873127033196887677745537315652683773494845915594164222932903013999514560631803189820381719335910474367565214723863987492854524086839376876272615424 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) = N3.frac (29491729705232872113909224591229085837446775454640275308782577260805855549514498664421174396017830066185911253986946295103790410467811664684511794204681626635769) (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134260533903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29491729705232872113909224591229085837446775454640275308782577260805855549514498664421174396017830066185911253986946295103790410467811664684511794204681626635769 : Int) * 1134260533903 + (1 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) * (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) = (29491729706068513861227050489839303144881953379444607041189977053637645515449207749839672043037636382515314048564400531160374635220798161806478833586531069513209 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 * 1134260533903 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) / q11EdgeS000G007082P01LogDown)) = N3.frac (29491729706068513861227050489839303144881953379444607041189977053637645515449207749839672043037636382515314048564400531160374635220798161806478833586531069513209) (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29491729706068513861227050489839303144881953379444607041189977053637645515449207749839672043037636382515314048564400531160374635220798161806478833586531069513209 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320) * (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Int) = (128123347806883808416872529600494295339420458814378249555464840813096015358829821251315730270697016857571862034016918548405782928869530335739456974824798430197897081156661252777 : Int) * 947835454464353021986825828822276004552360897607542216525357679032261309665769973300834749175440120994563475076090216086809812519312106998824776165728194993848320 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) / q11EdgeS000G007082P01LogDown)) + ((q11EdgeS000G007082P01LogK : Rat) * L2.hi)) = N3.frac (128123347806883808416872529600494295339420458814378249555464840813096015358829821251315730270697016857571862034016918548405782928869530335739456974824798430197897081156661252777) (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558457876131 : Int) * 90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 ≤ (128123347806804115409477229276220119708515808080401946808027094493285029430403397333525586804818089107506643155920672559988056914669082127161750264980533817509121107614308920663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66081097964630114203441109580278614594349696086862033786233560284789266841948910268821777464514394616396363672895817561211293868407038413322397863774440168128869347492771135488 rfl
  have hInt114 : (128123347806804115409477229276220119708515808080401946808027094493285029430403397333525586804818089107506643155920672559988056914669082127161750264980533817509121107614308920663 : Int) * 1099511627776 < ((1558457876131 : Int)+1) * 90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24311534945559802596755140269257900122023833119179513657667280382197323511613442226451311865723959207700647423685662091842925617763931263536959604423210263871130652507228864511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogK : Rat) * L2.lo))) = N3.frac (1558457876131) 1099511627776 := root129_rdn_cert (1558457876131 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558457876133 : Int)-1) * 90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 < (128123347806883808416872529600494295339420458814378249555464840813096015358829821251315730270697016857571862034016918548405782928869530335739456974824798430197897081156661252777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63311853338011662838324353387226399841013949726277955662663334429370668588446404710658853145982139609627291296398310434072375344293539062447748150687044490679790906266670333951 rfl
  have hInt118 : (128123347806883808416872529600494295339420458814378249555464840813096015358829821251315730270697016857571862034016918548405782928869530335739456974824798430197897081156661252777 : Int) * 1099511627776 ≤ (1558457876133 : Int) * 90392632910189916800196249849536514716373529206041547443900840666986590353562352495273089330238353824097011096581479653054219486170969676859357468197650432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27080779572178253961871896462310114875359579479763591781237506237615921765115947784614236184256214214469719800183169218981844141877430614411609317510605941320209093733329666048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) / q11EdgeS000G007082P01LogDown)) + ((q11EdgeS000G007082P01LogK : Rat) * L2.hi))) = N3.frac (1558457876133) 1099511627776 := root129_rup_cert (1558457876133 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082P01LogPositive.lo = N3.frac (1558457876131) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G007082P01LogPositive.hi = N3.frac (1558457876133) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558457876131 : Int) * 1099511627776 = (1558457876131 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogK : Rat) * L2.lo))) = q11EdgeS000G007082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558457876133 : Int) * 1099511627776 = (1558457876133 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082P01LogY * q11EdgeS000G007082P01LogP6) / ((1 : Rat) - (q11EdgeS000G007082P01LogY ^ 2))))) + ((q11EdgeS000G007082P01LogUp - q11EdgeS000G007082P01LogDown) / q11EdgeS000G007082P01LogDown)) + ((q11EdgeS000G007082P01LogK : Rat) * L2.hi))) = q11EdgeS000G007082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082P01LogValue : QI := ⟨((1558457876131 : Rat) / 1099511627776), ((1558457876133 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P01LogValue_exact : logI q11EdgeS000G007082P01LogArgument = q11EdgeS000G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P01LogArgument q11EdgeS000G007082P01LogK q11EdgeS000G007082P01LogPositive q11EdgeS000G007082P01LogValue q11EdgeS000G007082P01LogK_exact q11EdgeS000G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01LogArgument = N3.frac (25791805526821340076855302161730688691450609) (6250413646252715933443684898520103506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250413646252715933443684898520103506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250413646252715933443684898520103506249999 rfl
  have hInt7 : (0 : Int) * 6250413646252715933443684898520103506250000 < (25791805526821340076855302161730688691450609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25791805526821340076855302161730688691450608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P01LogPositive.lo = N3.frac (1558457876131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082P01LogPositive.hi = N3.frac (1558457876133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P01LogValue.lo = N3.frac (1558457876131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082P01LogValue.hi = N3.frac (1558457876133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558457876131 : Int) * 1099511627776 = (1558457876131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082P01LogPositive.lo = q11EdgeS000G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558457876133 : Int) * 1099511627776 = (1558457876133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P01LogPositive.hi = q11EdgeS000G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P01AtanMagnitude : Rat := ((5078456551316498228647 : Rat) / 32933010975000000000)
def q11EdgeS000G007082P01AtanReduced : Rat := ((32933010975000000000 : Rat) / 5078456551316498228647)
def q11EdgeS000G007082P01AtanRatio : Rat := ((32933010975000000000 : Rat) / 5078456551316498228647)
def q11EdgeS000G007082P01AtanDown : Rat := ((1782541021 : Rat) / 274877906944)
def q11EdgeS000G007082P01AtanUp : Rat := ((7130164085 : Rat) / 1099511627776)
def q11EdgeS000G007082P01AtanIndex : Nat := 0
theorem q11EdgeS000G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P01AtanArgument = q11EdgeS000G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P01AtanArgument = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt5 : (0 : Int) * 32933010975000000000 ≤ (5078456551316498228647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078456551316498228647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P01AtanMagnitude = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hInt8 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078456551316498228647 : Int) * 32933010975000000000 = (5078456551316498228647 : Int) * 32933010975000000000 := rfl
  have hBridge11 : q11EdgeS000G007082P01AtanArgument = q11EdgeS000G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P01AtanMagnitude = q11EdgeS000G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P01AtanMagnitude = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt5 : (1 : Int) * 32933010975000000000 < (5078456551316498228647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045523540341498228646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (32933010975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 32933010975000000000 * (5078456551316498228647 : Int) = (32933010975000000000 : Int) * 1 * (5078456551316498228647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P01AtanMagnitude) = N3.frac (32933010975000000000) (5078456551316498228647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P01AtanReduced = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hInt14 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (32933010975000000000 : Int) * 5078456551316498228647 = (32933010975000000000 : Int) * 5078456551316498228647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P01AtanMagnitude) = q11EdgeS000G007082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P01AtanIndex_exact : atIdx q11EdgeS000G007082P01AtanReduced = q11EdgeS000G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P01AtanReduced = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078456551316498228647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078456551316498228646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (32933010975000000000 : Int) * 8 < (1 : Int) * 5078456551316498228647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4814992463516498228646 rfl
  have hBridge13 : q11EdgeS000G007082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P01AtanIndex]
theorem q11EdgeS000G007082P01AtanRatio_exact : (q11EdgeS000G007082P01AtanReduced - (q11EdgeS000G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P01AtanReduced * ((q11EdgeS000G007082P01AtanIndex : Rat) / 4)) = q11EdgeS000G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P01AtanReduced = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((32933010975000000000 : Int) * 1 - (0 : Int) * 5078456551316498228647) * (5078456551316498228647 : Int) = (32933010975000000000 : Int) * 5078456551316498228647 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P01AtanReduced - ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (32933010975000000000) (5078456551316498228647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32933010975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078456551316498228647 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P01AtanReduced * ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P01AtanReduced * ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (32933010975000000000 : Int) * 1 * (5078456551316498228647 : Int) = (32933010975000000000 : Int) * 5078456551316498228647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P01AtanReduced - ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P01AtanReduced * ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (32933010975000000000) (5078456551316498228647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P01AtanRatio = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hInt35 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078456551316498228647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (32933010975000000000 : Int) * 5078456551316498228647 = (32933010975000000000 : Int) * 5078456551316498228647 := rfl
  have hBridge38 : ((q11EdgeS000G007082P01AtanReduced - ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P01AtanReduced * ((q11EdgeS000G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P01AtanDown_exact : rdn q11EdgeS000G007082P01AtanRatio = q11EdgeS000G007082P01AtanDown := by
  have hBridge1 : q11EdgeS000G007082P01AtanRatio = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hInt2 : 0 < (5078456551316498228647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7130164084 : Int) * 5078456551316498228647 ≤ (32933010975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335724255051540685652 rfl
  have hInt4 : (32933010975000000000 : Int) * 1099511627776 < ((7130164084 : Int)+1) * 5078456551316498228647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4742732296264957542994 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P01AtanRatio) = N3.frac (7130164084) 1099511627776 := root129_rdn_cert (7130164084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7130164084 : Int) * 274877906944 = (1782541021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P01AtanRatio) = q11EdgeS000G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P01AtanUp_exact : rup q11EdgeS000G007082P01AtanRatio = q11EdgeS000G007082P01AtanUp := by
  have hBridge1 : q11EdgeS000G007082P01AtanRatio = N3.frac (32933010975000000000) (5078456551316498228647) := rfl
  have hInt2 : 0 < (5078456551316498228647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7130164085 : Int)-1) * 5078456551316498228647 < (32933010975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335724255051540685651 rfl
  have hInt4 : (32933010975000000000 : Int) * 1099511627776 ≤ (7130164085 : Int) * 5078456551316498228647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4742732296264957542995 rfl
  have hBridge5 : (rup q11EdgeS000G007082P01AtanRatio) = N3.frac (7130164085) 1099511627776 := root129_rup_cert (7130164085 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P01AtanUp = N3.frac (7130164085) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7130164085 : Int) * 1099511627776 = (7130164085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P01AtanRatio) = q11EdgeS000G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P01AtanH0 : Rat := ((8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G007082P01AtanH1 : Rat := ((37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G007082P01AtanH2 : Rat := ((298922909615812783160462160941862254315745076874251046920457178985884733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G007082P01AtanH3 : Rat := ((565171600670399887479356159306867954688218182255 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G007082P01AtanH4 : Rat := ((831107903912633628108527 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P01AtanP1 : Rat := ((3177452491547722441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G007082P01AtanP2 : Rat := ((10096204336042829150364100934374998481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G007082P01AtanP3 : Rat := ((32080209622734206250283988733688647854120921148384612121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G007082P01AtanP4 : Rat := ((101933341995130024603228298000877932994930770654797789250501986368752307361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G007082P01AtanP5 : Rat := ((323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G007082P01AtanP6 : Rat := ((1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G007082P01AtanH6_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 6 0 = q11EdgeS000G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P01AtanH5_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 5 1 = q11EdgeS000G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3177452491547722441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH6)) = q11EdgeS000G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 5 0 q11EdgeS000G007082P01AtanH6 q11EdgeS000G007082P01AtanH5 q11EdgeS000G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21254c3ba288ac11 : q11EdgeS000G007082P01AtanH4 = N3.frac (831107903912633628108527) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanH4_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 4 2 = q11EdgeS000G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH4 = N3.frac (831107903912633628108527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21254c3ba288ac11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3177452491547722441 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-3177452491547722441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH5) = N3.frac (-3177452491547722441) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-3177452491547722441 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831107903912633628108527 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH5)) = N3.frac (831107903912633628108527) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831107903912633628108527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831107903912633628108527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH5)) = q11EdgeS000G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 4 1 q11EdgeS000G007082P01AtanH5 q11EdgeS000G007082P01AtanH4 q11EdgeS000G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca416c9dc0b42e07 : q11EdgeS000G007082P01AtanH3 = N3.frac (565171600670399887479356159306867954688218182255) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanH3_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 3 3 = q11EdgeS000G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH3 = N3.frac (565171600670399887479356159306867954688218182255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca416c9dc0b42e07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH4 = N3.frac (831107903912633628108527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21254c3ba288ac11
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3177452491547722441 : Int) * (831107903912633628108527 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-2640805880032202817869227876017045621354407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH4) = N3.frac (-2640805880032202817869227876017045621354407) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-2640805880032202817869227876017045621354407 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565171600670399887479356159306867954688218182255 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH4)) = N3.frac (565171600670399887479356159306867954688218182255) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565171600670399887479356159306867954688218182255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565171600670399887479356159306867954688218182255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH4)) = q11EdgeS000G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 3 2 q11EdgeS000G007082P01AtanH4 q11EdgeS000G007082P01AtanH3 q11EdgeS000G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_409b01f09462ee56 : q11EdgeS000G007082P01AtanH2 = N3.frac (298922909615812783160462160941862254315745076874251046920457178985884733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanH2_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 2 4 = q11EdgeS000G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH2 = N3.frac (298922909615812783160462160941862254315745076874251046920457178985884733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_409b01f09462ee56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH3 = N3.frac (565171600670399887479356159306867954688218182255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ca416c9dc0b42e07
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3177452491547722441 : Int) * (565171600670399887479356159306867954688218182255 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-1795805910702176561140468602282118708716096575764150003930291484455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH3) = N3.frac (-1795805910702176561140468602282118708716096575764150003930291484455) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-1795805910702176561140468602282118708716096575764150003930291484455 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298922909615812783160462160941862254315745076874251046920457178985884733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH3)) = N3.frac (298922909615812783160462160941862254315745076874251046920457178985884733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298922909615812783160462160941862254315745076874251046920457178985884733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298922909615812783160462160941862254315745076874251046920457178985884733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH3)) = q11EdgeS000G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 2 3 q11EdgeS000G007082P01AtanH3 q11EdgeS000G007082P01AtanH2 q11EdgeS000G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_186f29f4f76f8fa2 : q11EdgeS000G007082P01AtanH1 = N3.frac (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanH1_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 1 5 = q11EdgeS000G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH1 = N3.frac (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_186f29f4f76f8fa2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH2 = N3.frac (298922909615812783160462160941862254315745076874251046920457178985884733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_409b01f09462ee56
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3177452491547722441 : Int) * (298922909615812783160462160941862254315745076874251046920457178985884733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-949813343939458966568448695787615155633651348054658161036061975693610637619842593503393253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH2) = N3.frac (-949813343939458966568448695787615155633651348054658161036061975693610637619842593503393253) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-949813343939458966568448695787615155633651348054658161036061975693610637619842593503393253 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH2)) = N3.frac (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH2)) = q11EdgeS000G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 1 4 q11EdgeS000G007082P01AtanH2 q11EdgeS000G007082P01AtanH1 q11EdgeS000G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dab2d74d7d36db86 : q11EdgeS000G007082P01AtanH0 = N3.frac (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanH0_exact : hsum (-q11EdgeS000G007082P01AtanDown ^ 2) 0 6 = q11EdgeS000G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge8 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (-3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P01AtanH0 = N3.frac (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dab2d74d7d36db86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P01AtanH1 = N3.frac (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_186f29f4f76f8fa2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3177452491547722441 : Int) * (37643475029317363415274307873109520801075502263598447253594839442093272808988842487675680115227 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-119610353522418930444195869853210899378038735140052374374786198263573031425490570286290022131361434109504293709107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH1) = N3.frac (-119610353522418930444195869853210899378038735140052374374786198263573031425490570286290022131361434109504293709107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-119610353522418930444195869853210899378038735140052374374786198263573031425490570286290022131361434109504293709107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH1)) = N3.frac (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P01AtanDown ^ 2)) * q11EdgeS000G007082P01AtanH1)) = q11EdgeS000G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P01AtanDown ^ 2) 0 5 q11EdgeS000G007082P01AtanH1 q11EdgeS000G007082P01AtanH0 q11EdgeS000G007082P01AtanH1_exact hBridge33
theorem q11EdgeS000G007082P01AtanP0_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_66b97ae44af52fab : q11EdgeS000G007082P01AtanP1 = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP1_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP1 = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_66b97ae44af52fab
  have hBridge2 : q11EdgeS000G007082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP0 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3177452491547722441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (3177452491547722441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP0 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 0 q11EdgeS000G007082P01AtanP0 q11EdgeS000G007082P01AtanP1 q11EdgeS000G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe6e31490a87e98a : q11EdgeS000G007082P01AtanP2 = N3.frac (10096204336042829150364100934374998481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP2_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP2 = N3.frac (10096204336042829150364100934374998481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe6e31490a87e98a
  have hBridge2 : q11EdgeS000G007082P01AtanP1 = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_66b97ae44af52fab
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3177452491547722441 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10096204336042829150364100934374998481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP1 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (10096204336042829150364100934374998481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10096204336042829150364100934374998481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10096204336042829150364100934374998481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP1 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 1 q11EdgeS000G007082P01AtanP1 q11EdgeS000G007082P01AtanP2 q11EdgeS000G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ba6fe1e3536de19 : q11EdgeS000G007082P01AtanP3 = N3.frac (32080209622734206250283988733688647854120921148384612121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP3_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP3 = N3.frac (32080209622734206250283988733688647854120921148384612121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8ba6fe1e3536de19
  have hBridge2 : q11EdgeS000G007082P01AtanP2 = N3.frac (10096204336042829150364100934374998481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fe6e31490a87e98a
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10096204336042829150364100934374998481 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (32080209622734206250283988733688647854120921148384612121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP2 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (32080209622734206250283988733688647854120921148384612121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32080209622734206250283988733688647854120921148384612121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (32080209622734206250283988733688647854120921148384612121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP2 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 2 q11EdgeS000G007082P01AtanP2 q11EdgeS000G007082P01AtanP3 q11EdgeS000G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa69023bed0aa433 : q11EdgeS000G007082P01AtanP4 = N3.frac (101933341995130024603228298000877932994930770654797789250501986368752307361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP4_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP4 = N3.frac (101933341995130024603228298000877932994930770654797789250501986368752307361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fa69023bed0aa433
  have hBridge2 : q11EdgeS000G007082P01AtanP3 = N3.frac (32080209622734206250283988733688647854120921148384612121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8ba6fe1e3536de19
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32080209622734206250283988733688647854120921148384612121 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (101933341995130024603228298000877932994930770654797789250501986368752307361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP3 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (101933341995130024603228298000877932994930770654797789250501986368752307361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101933341995130024603228298000877932994930770654797789250501986368752307361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (101933341995130024603228298000877932994930770654797789250501986368752307361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP3 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 3 q11EdgeS000G007082P01AtanP3 q11EdgeS000G007082P01AtanP4 q11EdgeS000G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca3a4713fdccb015 : q11EdgeS000G007082P01AtanP5 = N3.frac (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP5_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP5 = N3.frac (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ca3a4713fdccb015
  have hBridge2 : q11EdgeS000G007082P01AtanP4 = N3.frac (101933341995130024603228298000877932994930770654797789250501986368752307361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fa69023bed0aa433
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101933341995130024603228298000877932994930770654797789250501986368752307361 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP4 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP4 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 4 q11EdgeS000G007082P01AtanP4 q11EdgeS000G007082P01AtanP5 q11EdgeS000G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f86eb48309a20093 : q11EdgeS000G007082P01AtanP6 = N3.frac (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanP6_exact : (q11EdgeS000G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P01AtanP6 = N3.frac (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f86eb48309a20093
  have hBridge2 : q11EdgeS000G007082P01AtanP5 = N3.frac (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ca3a4713fdccb015
  have hBridge3 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1782541021 : Int) * (1782541021 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (3177452491547722441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P01AtanDown ^ 2) = (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanDown) := pow_two q11EdgeS000G007082P01AtanDown
  have hBridge10 : (q11EdgeS000G007082P01AtanDown ^ 2) = N3.frac (3177452491547722441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323888351494211985441279469312650168242990149192654858884357573077528572035448826163149188201 : Int) * (3177452491547722441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P01AtanP5 * (q11EdgeS000G007082P01AtanDown ^ 2)) = N3.frac (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P01AtanP5 * (q11EdgeS000G007082P01AtanDown ^ 2)) = q11EdgeS000G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P01AtanDown ^ 2) 5 q11EdgeS000G007082P01AtanP5 q11EdgeS000G007082P01AtanP6 q11EdgeS000G007082P01AtanP5_exact hBridge19
def q11EdgeS000G007082P01AtanSeries : QI := ⟨((14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Rat) / (45045 * 2 ^ 494)), ((14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G007082P01AtanShifted : QI := ⟨((14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Rat) / (45045 * 2 ^ 494)), ((14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G007082P01AtanPositive : QI := ⟨((68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Rat) / (859165191650390625 * 2 ^ 494)), ((68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G007082P01AtanValue : QI := ⟨((214997345255 : Rat) / 137438953472), ((859989381021 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c3f8804d47332756 : q11EdgeS000G007082P01AtanSeries.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e314794b31bad55 : q11EdgeS000G007082P01AtanSeries.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanSeries_exact : atser q11EdgeS000G007082P01AtanRatio = q11EdgeS000G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P01AtanRatio q11EdgeS000G007082P01AtanDown q11EdgeS000G007082P01AtanUp q11EdgeS000G007082P01AtanH0 q11EdgeS000G007082P01AtanP6 q11EdgeS000G007082P01AtanSeries
    q11EdgeS000G007082P01AtanDown_exact q11EdgeS000G007082P01AtanUp_exact q11EdgeS000G007082P01AtanH0_exact q11EdgeS000G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01AtanDown = N3.frac (1782541021) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G007082P01AtanUp = N3.frac (7130164085) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082P01AtanH0 = N3.frac (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dab2d74d7d36db86
  have hBridge7 : q11EdgeS000G007082P01AtanP6 = N3.frac (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f86eb48309a20093
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1782541021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782541021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1782541021 : Int) * (8532877356553156985478735425817498153763202997025033241653177504158700548108439182464115745801383182028075869857110733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (15210203915218045493668547219725592918674674862547262717135394756157281821058476799025990177382974040504555211720557290111878393 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) = N3.frac (15210203915218045493668547219725592918674674862547262717135394756157281821058476799025990177382974040504555211720557290111878393) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1782541021 : Int) * (1029139849438568363714324970031992387990367485169774065920110550088558563980569644717624730050559996299620118641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) = N3.frac (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat)) = N3.frac (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((15210203915218045493668547219725592918674674862547262717135394756157281821058476799025990177382974040504555211720557290111878393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) - ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat))) = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((15210203915218045493668547219725592918674674862547262717135394756157281821058476799025990177382974040504555211720557290111878393 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1834483997970011927833632184406622113952577795179731421804555164387730823056218438656562042999174597425681068194469272461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (14940256690702376549372692925107885715078628331447052372736812769536307211558832846374006965265335024524988233516896455972333717364210845690153643747189 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) + ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat))) = N3.frac (14940256690702376549372692925107885715078628331447052372736812769536307211558832846374006965265335024524988233516896455972333717364210845690153643747189) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7130164085 : Int) * 274877906944 - (1782541021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G007082P01AtanUp - q11EdgeS000G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14940256690702376549372692925107885715078628331447052372736812769536307211558832846374006965265335024524988233516896455972333717364210845690153643747189 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) + ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P01AtanUp - q11EdgeS000G007082P01AtanDown)) = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P01AtanSeries.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3f8804d47332756
  have hBridge52 : q11EdgeS000G007082P01AtanSeries.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e314794b31bad55
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) - ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat))) = q11EdgeS000G007082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanH0) + ((q11EdgeS000G007082P01AtanDown * q11EdgeS000G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P01AtanUp - q11EdgeS000G007082P01AtanDown)) = q11EdgeS000G007082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1f81f7dba68b009e : q11EdgeS000G007082P01AtanShifted.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91ea9e3bdd7a1490 : q11EdgeS000G007082P01AtanShifted.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanShifted_exact : atanS q11EdgeS000G007082P01AtanReduced = q11EdgeS000G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P01AtanReduced q11EdgeS000G007082P01AtanRatio q11EdgeS000G007082P01AtanIndex q11EdgeS000G007082P01AtanSeries q11EdgeS000G007082P01AtanShifted
    q11EdgeS000G007082P01AtanIndex_exact q11EdgeS000G007082P01AtanRatio_exact q11EdgeS000G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01AtanSeries.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c3f8804d47332756
  have hBridge5 : q11EdgeS000G007082P01AtanSeries.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1e314794b31bad55
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P01AtanSeries.lo) = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P01AtanSeries.hi) = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P01AtanShifted.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f81f7dba68b009e
  have hBridge17 : q11EdgeS000G007082P01AtanShifted.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91ea9e3bdd7a1490
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P01AtanSeries.lo) = q11EdgeS000G007082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P01AtanSeries.hi) = q11EdgeS000G007082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9ecaee57a166235 : q11EdgeS000G007082P01AtanPositive.lo = N3.frac (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69ad2b3debbdaa74 : q11EdgeS000G007082P01AtanPositive.hi = N3.frac (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P01AtanPositive_exact : atanP q11EdgeS000G007082P01AtanMagnitude = q11EdgeS000G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P01AtanMagnitude q11EdgeS000G007082P01AtanReduced q11EdgeS000G007082P01AtanShifted q11EdgeS000G007082P01AtanPositive
    q11EdgeS000G007082P01AtanReduced_exact q11EdgeS000G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01AtanMagnitude = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt7 : (1 : Int) * 32933010975000000000 < (5078456551316498228647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045523540341498228646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P01AtanShifted.lo = N3.frac (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f81f7dba68b009e
  have hBridge24 : q11EdgeS000G007082P01AtanShifted.hi = N3.frac (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91ea9e3bdd7a1490
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (14940256692797765370870012117734720334362798843444477978635068259160609676972714237290359570463944680806682941400707514260606356405239078033254263236469 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P01AtanShifted.hi) = N3.frac (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (14940256690702376549372692912394911609146445671559981334798921519844943090963294093268439676058360420745394453626921497988053757204241043102481585592459 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P01AtanShifted.lo) = N3.frac (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P01AtanPositive.lo = N3.frac (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9ecaee57a166235
  have hBridge46 : q11EdgeS000G007082P01AtanPositive.hi = N3.frac (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ad2b3debbdaa74
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P01AtanShifted.hi) = q11EdgeS000G007082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P01AtanShifted.lo) = q11EdgeS000G007082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P01AtanValue_exact : atanI q11EdgeS000G007082P01AtanArgument = q11EdgeS000G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P01AtanArgument q11EdgeS000G007082P01AtanMagnitude q11EdgeS000G007082P01AtanPositive q11EdgeS000G007082P01AtanValue
    q11EdgeS000G007082P01AtanMagnitude_exact q11EdgeS000G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01AtanArgument = N3.frac (5078456551316498228647) (32933010975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (32933010975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32933010974999999999 rfl
  have hInt7 : (0 : Int) * 32933010975000000000 ≤ (5078456551316498228647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078456551316498228647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P01AtanPositive.lo = N3.frac (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a9ecaee57a166235
  have hBridge10 : q11EdgeS000G007082P01AtanPositive.hi = N3.frac (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_69ad2b3debbdaa74
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719978762040 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5059920776313581360255711151516906339238358846047017969347506936174899912681766352359906287703533632112732972959855542318321578757034501543895182491384978296052645888 rfl
  have hInt13 : (68741307662804696654079558105206180354325505797069912847353571324986187375343073253303610224869603233127337858596112031695131465133245483957800104301874466370001196063 : Int) * 1099511627776 < ((1719978762040 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38883567801493878034301803603493461236525892196560364996418344703301621954548340634614840091201152568166768312153819872783382816390947002087930123108615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P01AtanPositive.lo) = N3.frac (1719978762040) 1099511627776 := root129_rdn_cert (1719978762040 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719978762042 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5059921017895464908571816413680576052386202384505476425508687298349782877188977163174927758375531283322206563945336433216437157403388283082631769386226466087675887615 rfl
  have hInt17 : (68741307662844663024338210622049605482513510068001575110110248772584242955218774081020453891762012623120143270936760226495672812333369029851415710125499696458961103841 : Int) * 1099511627776 ≤ (1719978762042 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38883567559911994485985698341329791523378048658101906540257164341126738990041129823799818620529154916957294721168338981885267237744593220549193536213773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G007082P01AtanPositive.hi) = N3.frac (1719978762042) 1099511627776 := root129_rup_cert (1719978762042 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P01AtanValue.lo = N3.frac (214997345255) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G007082P01AtanValue.hi = N3.frac (859989381021) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719978762040 : Int) * 137438953472 = (214997345255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P01AtanPositive.lo) = q11EdgeS000G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719978762042 : Int) * 549755813888 = (859989381021 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P01AtanPositive.hi) = q11EdgeS000G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P01 : EV := ⟨⟨((-313969139277 : Rat) / 549755813888), ((-627938278551 : Rat) / 1099511627776)⟩, ⟨((1558457876131 : Rat) / 2199023255552), ((1558457876133 : Rat) / 2199023255552)⟩, ⟨((214997345255 : Rat) / 137438953472), ((859989381021 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G007082P01AtU_exact : edge q11EdgeS000G007082P01U q11EdgeS000G007082Y = q11EdgeS000G007082P01 := by
  refine q11Edge082_exact q11EdgeS000G007082P01U q11EdgeS000G007082Y q11EdgeS000G007082P01LogArgument q11EdgeS000G007082P01AtanArgument q11EdgeS000G007082P01LogValue q11EdgeS000G007082P01AtanValue q11EdgeS000G007082P01
    q11EdgeS000G007082P01LogArgument_exact q11EdgeS000G007082P01AtanArgument_exact q11EdgeS000G007082P01LogValue_exact q11EdgeS000G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P01U = N3.frac (5078456551316498228647) (2500082727881762702500) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (2500082727881762702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500082727881762702499 rfl
  have hInt18 : (0 : Int) * 2500082727881762702500 ≤ (5078456551316498228647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078456551316498228647 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P01LogValue.lo = N3.frac (1558457876131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082P01LogValue.hi = N3.frac (1558457876133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558457876131 : Int) * (2199023255552 : Int) = (1558457876131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) = N3.frac (1558457876131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558457876133 : Int) * (2199023255552 : Int) = (1558457876133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) = N3.frac (1558457876133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P01AtanValue.lo = N3.frac (214997345255) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G007082P01AtanValue.hi = N3.frac (859989381021) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558457876131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640565379421 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640565379421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078456551316498228647 : Int) * (-640565379421 : Int) * (5497740059415878738979879649280000 : Int) = (-3253083447667115844890339966473387 : Int) * 2500082727881762702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3253083447667115844890339966473387) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073777355354663816207007744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (214997345255 : Int) * (1073777355354663816207007744 : Int) = (22126593533996184917578125 : Int) * 1000033091152705081 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.lo) = N3.frac (22126593533996184917578125) (1073777355354663816207007744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073777355354663816207007744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3253083447667115844890339966473387 : Int) * 1073777355354663816207007744 + (22126593533996184917578125 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (-3139795288773055378112339966473387 : Int) * 5497740059415878738979879649280000 * 1073777355354663816207007744 := rfl
  have hBridge57 : ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.lo)) = N3.frac (-3139795288773055378112339966473387) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558457876133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640565379419 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640565379419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500082727881762702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078456551316498228647 : Int) * (-640565379419 : Int) * (5497740059415878738979879649280000 : Int) = (-3253083447656958931787706970016093 : Int) * 2500082727881762702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3253083447656958931787706970016093) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (859989381021 : Int) * (4295109421418655264828030976 : Int) = (88506374136087655329609375 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.hi) = N3.frac (88506374136087655329609375) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497740059415878738979879649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3253083447656958931787706970016093 : Int) * 4295109421418655264828030976 + (88506374136087655329609375 : Int) * 5497740059415878738979879649280000) * (5497740059415878738979879649280000 : Int) = (-3139795288762766732965806970016093 : Int) * 5497740059415878738979879649280000 * 4295109421418655264828030976 := rfl
  have hBridge77 : ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.hi)) = N3.frac (-3139795288762766732965806970016093) (5497740059415878738979879649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-627938278554 : Int) * 5497740059415878738979879649280000 ≤ (-3139795288773055378112339966473387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4694477490943846281525458987122688 rfl
  have hInt80 : (-3139795288773055378112339966473387 : Int) * 1099511627776 < ((-627938278554 : Int)+1) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 803262568472032457454420662157311 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.lo))) = N3.frac (-627938278554) 1099511627776 := root129_rdn_cert (-627938278554 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497740059415878738979879649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-627938278551 : Int)-1) * 5497740059415878738979879649280000 < (-3139795288762766732965806970016093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5011482344786225781219866896760831 rfl
  have hInt84 : (-3139795288762766732965806970016093 : Int) * 1099511627776 ≤ (-627938278551 : Int) * 5497740059415878738979879649280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486257714629652957760012752519168 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.hi))) = N3.frac (-627938278551) 1099511627776 := root129_rup_cert (-627938278551 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P01.g.lo = N3.frac (-313969139277) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-627938278554 : Int) * 549755813888 = (-313969139277 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.lo))) = q11EdgeS000G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P01.g.hi = N3.frac (-627938278551) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-627938278551 : Int) * 1099511627776 = (-627938278551 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P01AtanValue.hi))) = q11EdgeS000G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P01.l.lo = N3.frac (1558457876131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558457876131 : Int) * 2199023255552 = (1558457876131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.lo) = q11EdgeS000G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P01.l.hi = N3.frac (1558457876133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558457876133 : Int) * 2199023255552 = (1558457876133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P01LogValue.hi) = q11EdgeS000G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P01.a.lo = N3.frac (214997345255) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214997345255 : Int) * 137438953472 = (214997345255 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G007082P01AtanValue.lo = q11EdgeS000G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P01.a.hi = N3.frac (859989381021) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859989381021 : Int) * 549755813888 = (859989381021 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G007082P01AtanValue.hi = q11EdgeS000G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P01_exact : edge (q11EdgeS000G007082X - pinnedEdge 1) q11EdgeS000G007082Y = q11EdgeS000G007082P01 := by
  rw [q11EdgeS000G007082P01U_exact]
  exact q11EdgeS000G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
