/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082P05U : Rat := ((14835374003374371493 : Rat) / 9882386726127222500)
def q11EdgeS003G011082P05LogArgument : Rat := ((226067913304212605850389553222771049049 : Rat) / 97661567404735522966513255564506250000)
def q11EdgeS003G011082P05AtanArgument : Rat := ((14835374003374371493 : Rat) / 2445320323437500000)
theorem q11EdgeS003G011082P05U_exact : q11EdgeS003G011082X - pinnedEdge 5 = q11EdgeS003G011082P05U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (28 : Int) * 19764773452254445000) * (9882386726127222500 : Int) = (14835374003374371493 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 5) = N3.frac (14835374003374371493) (9882386726127222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P05U = N3.frac (14835374003374371493) (9882386726127222500) := rfl
  have hInt9 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14835374003374371493 : Int) * 9882386726127222500 = (14835374003374371493 : Int) * 9882386726127222500 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 5) = q11EdgeS003G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P05LogArgument_exact : q11EdgeS003G011082P05U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P05LogArgument := by
  have hBridge1 : q11EdgeS003G011082P05U = N3.frac (14835374003374371493) (9882386726127222500) := rfl
  have hInt2 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14835374003374371493 : Int) * (14835374003374371493 : Int) * (97661567404735522966513255564506250000 : Int) = (220088321819996126238573146972771049049 : Int) * 9882386726127222500 * 9882386726127222500 := rfl
  have hBridge6 : (q11EdgeS003G011082P05U * q11EdgeS003G011082P05U) = N3.frac (220088321819996126238573146972771049049) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05U ^ 2) = (q11EdgeS003G011082P05U * q11EdgeS003G011082P05U) := pow_two q11EdgeS003G011082P05U
  have hBridge8 : (q11EdgeS003G011082P05U ^ 2) = N3.frac (220088321819996126238573146972771049049) (97661567404735522966513255564506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((220088321819996126238573146972771049049 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 97661567404735522966513255564506250000) * (97661567404735522966513255564506250000 : Int) = (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P05U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P05LogArgument = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := rfl
  have hInt23 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 = (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 := rfl
  have hBridge26 : ((q11EdgeS003G011082P05U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P05AtanArgument_exact : q11EdgeS003G011082P05U / q11EdgeS003G011082Y = q11EdgeS003G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P05U = N3.frac (14835374003374371493) (9882386726127222500) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14835374003374371493 : Int) * 3952954690450889 * (2445320323437500000 : Int) = (14835374003374371493 : Int) * 9882386726127222500 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P05U / q11EdgeS003G011082Y) = N3.frac (14835374003374371493) (2445320323437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P05AtanArgument = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hInt10 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14835374003374371493 : Int) * 2445320323437500000 = (14835374003374371493 : Int) * 2445320323437500000 := rfl
  have hBridge13 : (q11EdgeS003G011082P05U / q11EdgeS003G011082Y) = q11EdgeS003G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P05LogK : Int := 1
def q11EdgeS003G011082P05LogDown : Rat := ((2485507657 : Rat) / 2147483648)
def q11EdgeS003G011082P05LogUp : Rat := ((1272579920385 : Rat) / 1099511627776)
def q11EdgeS003G011082P05LogY : Rat := ((338024009 : Rat) / 4632991305)
theorem q11EdgeS003G011082P05LogK_exact : logRed q11EdgeS003G011082P05LogArgument = q11EdgeS003G011082P05LogK := by
  have hBridge1 : q11EdgeS003G011082P05LogArgument = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := rfl
  have hInt2 : (97661567404735522966513255564506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4709830084530335722434689201474173449 : Int) * 226067913304212605850389553222771049049 + (-10902358906596331097757234320062844306 : Int) * 97661567404735522966513255564506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P05LogArgument.num = (226067913304212605850389553222771049049 : Int) ∧ q11EdgeS003G011082P05LogArgument.den = (97661567404735522966513255564506250000 : Nat) := N3.canonical hInt2 (4709830084530335722434689201474173449) (-10902358906596331097757234320062844306) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 226067913304212605850389553222771049049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (226067913304212605850389553222771049049 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 226067913304212605850389553222771049049 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 97661567404735522966513255564506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97661567404735522966513255564506250000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97661567404735522966513255564506250000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195323134809471045933026511129012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226067913304212605850389553222771049049 : Int) * 1 * (195323134809471045933026511129012500000 : Int) = (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (226067913304212605850389553222771049049) (195323134809471045933026511129012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195323134809471045933026511129012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195323134809471045933026511129012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (226067913304212605850389553222771049049 : Int) * 3 ≤ (4 : Int) * 195323134809471045933026511129012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103088799325246366180937384847736852853 rfl
  have hBridge42 : (q11EdgeS003G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195323134809471045933026511129012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195323134809471045933026511129012499999 rfl
  have hInt45 : (2 : Int) * 195323134809471045933026511129012500000 ≤ (226067913304212605850389553222771049049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287557470293695725685115637410288147147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 226067913304212605850389553222771049049 : Int) - (Nat.log2 97661567404735522966513255564506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G011082P05LogDown_exact : rdn (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK) = q11EdgeS003G011082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogArgument = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := rfl
  have hInt10 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195323134809471045933026511129012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226067913304212605850389553222771049049 : Int) * 1 * (195323134809471045933026511129012500000 : Int) = (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK) = N3.frac (226067913304212605850389553222771049049) (195323134809471045933026511129012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195323134809471045933026511129012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272579920384 : Int) * 195323134809471045933026511129012500000 ≤ (226067913304212605850389553222771049049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48486293936433858954365686692326785024 rfl
  have hInt18 : (226067913304212605850389553222771049049 : Int) * 1099511627776 < ((1272579920384 : Int)+1) * 195323134809471045933026511129012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146836840873037186978660824436685714975 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK)) = N3.frac (1272579920384) 1099511627776 := root129_rdn_cert (1272579920384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P05LogDown = N3.frac (2485507657) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272579920384 : Int) * 2147483648 = (2485507657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK)) = q11EdgeS003G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P05LogUp_exact : rup (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK) = q11EdgeS003G011082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogArgument = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := rfl
  have hInt10 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195323134809471045933026511129012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226067913304212605850389553222771049049 : Int) * 1 * (195323134809471045933026511129012500000 : Int) = (226067913304212605850389553222771049049 : Int) * 97661567404735522966513255564506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK) = N3.frac (226067913304212605850389553222771049049) (195323134809471045933026511129012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195323134809471045933026511129012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272579920385 : Int)-1) * 195323134809471045933026511129012500000 < (226067913304212605850389553222771049049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48486293936433858954365686692326785023 rfl
  have hInt18 : (226067913304212605850389553222771049049 : Int) * 1099511627776 ≤ (1272579920385 : Int) * 195323134809471045933026511129012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146836840873037186978660824436685714976 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK)) = N3.frac (1272579920385) 1099511627776 := root129_rup_cert (1272579920385 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P05LogUp = N3.frac (1272579920385) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272579920385 : Int) * 1099511627776 = (1272579920385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P05LogArgument / pow2z q11EdgeS003G011082P05LogK)) = q11EdgeS003G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P05LogY_exact : logCoordinate q11EdgeS003G011082P05LogDown = q11EdgeS003G011082P05LogY := by
  have hBridge1 : q11EdgeS003G011082P05LogDown = N3.frac (2485507657) (2147483648) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2485507657 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (338024009 : Int) * 2147483648 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P05LogDown - (1 : Rat)) = N3.frac (338024009) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((2485507657 : Int) * 1 + (1 : Int) * 2147483648) * (2147483648 : Int) = (4632991305 : Int) * 2147483648 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P05LogDown + (1 : Rat)) = N3.frac (4632991305) (2147483648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338024009 : Int) * 2147483648 * (4632991305 : Int) = (338024009 : Int) * 2147483648 * (4632991305 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P05LogDown - (1 : Rat)) / (q11EdgeS003G011082P05LogDown + (1 : Rat))) = N3.frac (338024009) (4632991305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P05LogDown = ((q11EdgeS003G011082P05LogDown - (1 : Rat)) / (q11EdgeS003G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P05LogDown = N3.frac (338024009) (4632991305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt23 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338024009 : Int) * 4632991305 = (338024009 : Int) * 4632991305 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P05LogDown = q11EdgeS003G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P05LogH0 : Rat := ((39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348 : Rat) / 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125)
def q11EdgeS003G011082P05LogH1 : Rat := ((607308011924321619575330582722978123007730949468491268932242144271789088042583 : Rat) / 1816101415183927056976917004904282556672883593768319079094108375519884801953125)
def q11EdgeS003G011082P05LogH2 : Rat := ((16986431048326117002237367015453800762168126352159692620768 : Rat) / 84609109964430548342260690617135271081632348372472767703125)
def q11EdgeS003G011082P05LogH3 : Rat := ((565455321300880448306158585709982431903 : Rat) / 3941796107376579379039605537522162733125)
def q11EdgeS003G011082P05LogH4 : Rat := ((2927642405311179284 : Rat) / 26234521417140181475)
def q11EdgeS003G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P05LogP1 : Rat := ((114260230660432081 : Rat) / 21464608432205603025)
def q11EdgeS003G011082P05LogP2 : Rat := ((13055400310575143385047793613990561 : Rat) / 460729415147911875472161686203889150625)
def q11EdgeS003G011082P05LogP3 : Rat := ((1491713050850592510859727711987591338635326915587441 : Rat) / 9889376489349025130913587214989836879671313446133180640625)
def q11EdgeS003G011082P05LogP4 : Rat := ((170443477269365550355225618139181015419813933452716248748154997094721 : Rat) / 212271593982536928737561727845955104026700679791102230023986693242583937890625)
def q11EdgeS003G011082P05LogP5 : Rat := ((19474911027363820123547948801286939045672152242912857409674309306949802887645544144401 : Rat) / 4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625)
def q11EdgeS003G011082P05LogP6 : Rat := ((2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481 : Rat) / 97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625)
theorem q11EdgeS003G011082P05LogH6_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 6 0 = q11EdgeS003G011082P05LogH6 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P05LogH5_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 5 1 = q11EdgeS003G011082P05LogH5 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 21464608432205603025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH6)) = q11EdgeS003G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 5 0 q11EdgeS003G011082P05LogH6 q11EdgeS003G011082P05LogH5 q11EdgeS003G011082P05LogH6_exact hBridge32
theorem q11EdgeS003G011082P05LogH4_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 4 2 = q11EdgeS003G011082P05LogH4 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH4 = N3.frac (2927642405311179284) (26234521417140181475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236110692754261633275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (1 : Int) * (236110692754261633275 : Int) = (114260230660432081 : Int) * 21464608432205603025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH5) = N3.frac (114260230660432081) (236110692754261633275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236110692754261633275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26234521417140181475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 236110692754261633275 + (114260230660432081 : Int) * 9) * (26234521417140181475 : Int) = (2927642405311179284 : Int) * 9 * 236110692754261633275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH5)) = N3.frac (2927642405311179284) (26234521417140181475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26234521417140181475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26234521417140181475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2927642405311179284 : Int) * 26234521417140181475 = (2927642405311179284 : Int) * 26234521417140181475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH5)) = q11EdgeS003G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 4 1 q11EdgeS003G011082P05LogH5 q11EdgeS003G011082P05LogH4 q11EdgeS003G011082P05LogH5_exact hBridge32
theorem q11EdgeS003G011082P05LogH3_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 3 3 = q11EdgeS003G011082P05LogH3 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH3 = N3.frac (565455321300880448306158585709982431903) (3941796107376579379039605537522162733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH4 = N3.frac (2927642405311179284) (26234521417140181475) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26234521417140181475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (563113729625225625577086505360308961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (2927642405311179284 : Int) * (563113729625225625577086505360308961875 : Int) = (334513096522117532724582907096210004 : Int) * 21464608432205603025 * 26234521417140181475 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH4) = N3.frac (334513096522117532724582907096210004) (563113729625225625577086505360308961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (563113729625225625577086505360308961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3941796107376579379039605537522162733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 563113729625225625577086505360308961875 + (334513096522117532724582907096210004 : Int) * 7) * (3941796107376579379039605537522162733125 : Int) = (565455321300880448306158585709982431903 : Int) * 7 * 563113729625225625577086505360308961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH4)) = N3.frac (565455321300880448306158585709982431903) (3941796107376579379039605537522162733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3941796107376579379039605537522162733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3941796107376579379039605537522162733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (565455321300880448306158585709982431903 : Int) * 3941796107376579379039605537522162733125 = (565455321300880448306158585709982431903 : Int) * 3941796107376579379039605537522162733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH4)) = q11EdgeS003G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 3 2 q11EdgeS003G011082P05LogH4 q11EdgeS003G011082P05LogH3 q11EdgeS003G011082P05LogH4_exact hBridge32
theorem q11EdgeS003G011082P05LogH2_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 2 4 = q11EdgeS003G011082P05LogH2 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH2 = N3.frac (16986431048326117002237367015453800762168126352159692620768) (84609109964430548342260690617135271081632348372472767703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH3 = N3.frac (565455321300880448306158585709982431903) (3941796107376579379039605537522162733125) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3941796107376579379039605537522162733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (565455321300880448306158585709982431903 : Int) * (84609109964430548342260690617135271081632348372472767703125 : Int) = (64609055440007333785228892026746545841656677665139080143 : Int) * 21464608432205603025 * 3941796107376579379039605537522162733125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH3) = N3.frac (64609055440007333785228892026746545841656677665139080143) (84609109964430548342260690617135271081632348372472767703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84609109964430548342260690617135271081632348372472767703125 + (64609055440007333785228892026746545841656677665139080143 : Int) * 5) * (84609109964430548342260690617135271081632348372472767703125 : Int) = (16986431048326117002237367015453800762168126352159692620768 : Int) * 5 * 84609109964430548342260690617135271081632348372472767703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH3)) = N3.frac (16986431048326117002237367015453800762168126352159692620768) (84609109964430548342260690617135271081632348372472767703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16986431048326117002237367015453800762168126352159692620768 : Int) * 84609109964430548342260690617135271081632348372472767703125 = (16986431048326117002237367015453800762168126352159692620768 : Int) * 84609109964430548342260690617135271081632348372472767703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH3)) = q11EdgeS003G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 2 3 q11EdgeS003G011082P05LogH3 q11EdgeS003G011082P05LogH2 q11EdgeS003G011082P05LogH3_exact hBridge32
theorem q11EdgeS003G011082P05LogH1_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 1 5 = q11EdgeS003G011082P05LogH1 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH1 = N3.frac (607308011924321619575330582722978123007730949468491268932242144271789088042583) (1816101415183927056976917004904282556672883593768319079094108375519884801953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH2 = N3.frac (16986431048326117002237367015453800762168126352159692620768) (84609109964430548342260690617135271081632348372472767703125) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84609109964430548342260690617135271081632348372472767703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (16986431048326117002237367015453800762168126352159692620768 : Int) * (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) = (1940873529679267249691581088217270783436418212384909234206019098494154058208 : Int) * 21464608432205603025 * 84609109964430548342260690617135271081632348372472767703125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH2) = N3.frac (1940873529679267249691581088217270783436418212384909234206019098494154058208) (1816101415183927056976917004904282556672883593768319079094108375519884801953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1816101415183927056976917004904282556672883593768319079094108375519884801953125 + (1940873529679267249691581088217270783436418212384909234206019098494154058208 : Int) * 3) * (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) = (607308011924321619575330582722978123007730949468491268932242144271789088042583 : Int) * 3 * 1816101415183927056976917004904282556672883593768319079094108375519884801953125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH2)) = N3.frac (607308011924321619575330582722978123007730949468491268932242144271789088042583) (1816101415183927056976917004904282556672883593768319079094108375519884801953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (607308011924321619575330582722978123007730949468491268932242144271789088042583 : Int) * 1816101415183927056976917004904282556672883593768319079094108375519884801953125 = (607308011924321619575330582722978123007730949468491268932242144271789088042583 : Int) * 1816101415183927056976917004904282556672883593768319079094108375519884801953125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH2)) = q11EdgeS003G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 1 4 q11EdgeS003G011082P05LogH2 q11EdgeS003G011082P05LogH1 q11EdgeS003G011082P05LogH2_exact hBridge32
theorem q11EdgeS003G011082P05LogH0_exact : hsum (q11EdgeS003G011082P05LogY ^ 2) 0 6 = q11EdgeS003G011082P05LogH0 := by
  have hBridge1 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt2 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge6 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge8 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P05LogH0 = N3.frac (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348) (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P05LogH1 = N3.frac (607308011924321619575330582722978123007730949468491268932242144271789088042583) (1816101415183927056976917004904282556672883593768319079094108375519884801953125) := rfl
  have hInt19 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1816101415183927056976917004904282556672883593768319079094108375519884801953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (114260230660432081 : Int) * (607308011924321619575330582722978123007730949468491268932242144271789088042583 : Int) * (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) = (69391153524401424969802316437387419630510718359857920186771374491439131048555680383145307305223 : Int) * 21464608432205603025 * 1816101415183927056976917004904282556672883593768319079094108375519884801953125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH1) = N3.frac (69391153524401424969802316437387419630510718359857920186771374491439131048555680383145307305223) (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 + (69391153524401424969802316437387419630510718359857920186771374491439131048555680383145307305223 : Int) * 1) * (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) = (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348 : Int) * 1 * 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH1)) = N3.frac (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348) (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348 : Int) * 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 = (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348 : Int) * 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P05LogY ^ 2) * q11EdgeS003G011082P05LogH1)) = q11EdgeS003G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 0 5 q11EdgeS003G011082P05LogH1 q11EdgeS003G011082P05LogH0 q11EdgeS003G011082P05LogH1_exact hBridge32
theorem q11EdgeS003G011082P05LogP0_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P05LogP0 := by
  have hBridge1 : q11EdgeS003G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P05LogP1_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P05LogP1 := by
  have hBridge1 : q11EdgeS003G011082P05LogP1 = N3.frac (114260230660432081) (21464608432205603025) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (114260230660432081 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 1 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP0 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114260230660432081 : Int) * 21464608432205603025 = (114260230660432081 : Int) * 21464608432205603025 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP0 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 0 q11EdgeS003G011082P05LogP0 q11EdgeS003G011082P05LogP1 q11EdgeS003G011082P05LogP0_exact hBridge19
theorem q11EdgeS003G011082P05LogP2_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P05LogP2 := by
  have hBridge1 : q11EdgeS003G011082P05LogP2 = N3.frac (13055400310575143385047793613990561) (460729415147911875472161686203889150625) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP1 = N3.frac (114260230660432081) (21464608432205603025) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (460729415147911875472161686203889150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114260230660432081 : Int) * (114260230660432081 : Int) * (460729415147911875472161686203889150625 : Int) = (13055400310575143385047793613990561 : Int) * 21464608432205603025 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP1 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (13055400310575143385047793613990561) (460729415147911875472161686203889150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (460729415147911875472161686203889150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (460729415147911875472161686203889150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13055400310575143385047793613990561 : Int) * 460729415147911875472161686203889150625 = (13055400310575143385047793613990561 : Int) * 460729415147911875472161686203889150625 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP1 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 1 q11EdgeS003G011082P05LogP1 q11EdgeS003G011082P05LogP2 q11EdgeS003G011082P05LogP1_exact hBridge19
theorem q11EdgeS003G011082P05LogP3_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P05LogP3 := by
  have hBridge1 : q11EdgeS003G011082P05LogP3 = N3.frac (1491713050850592510859727711987591338635326915587441) (9889376489349025130913587214989836879671313446133180640625) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP2 = N3.frac (13055400310575143385047793613990561) (460729415147911875472161686203889150625) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (460729415147911875472161686203889150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9889376489349025130913587214989836879671313446133180640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13055400310575143385047793613990561 : Int) * (114260230660432081 : Int) * (9889376489349025130913587214989836879671313446133180640625 : Int) = (1491713050850592510859727711987591338635326915587441 : Int) * 460729415147911875472161686203889150625 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP2 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (1491713050850592510859727711987591338635326915587441) (9889376489349025130913587214989836879671313446133180640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9889376489349025130913587214989836879671313446133180640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9889376489349025130913587214989836879671313446133180640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1491713050850592510859727711987591338635326915587441 : Int) * 9889376489349025130913587214989836879671313446133180640625 = (1491713050850592510859727711987591338635326915587441 : Int) * 9889376489349025130913587214989836879671313446133180640625 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP2 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 2 q11EdgeS003G011082P05LogP2 q11EdgeS003G011082P05LogP3 q11EdgeS003G011082P05LogP2_exact hBridge19
theorem q11EdgeS003G011082P05LogP4_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P05LogP4 := by
  have hBridge1 : q11EdgeS003G011082P05LogP4 = N3.frac (170443477269365550355225618139181015419813933452716248748154997094721) (212271593982536928737561727845955104026700679791102230023986693242583937890625) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP3 = N3.frac (1491713050850592510859727711987591338635326915587441) (9889376489349025130913587214989836879671313446133180640625) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (9889376489349025130913587214989836879671313446133180640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (212271593982536928737561727845955104026700679791102230023986693242583937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1491713050850592510859727711987591338635326915587441 : Int) * (114260230660432081 : Int) * (212271593982536928737561727845955104026700679791102230023986693242583937890625 : Int) = (170443477269365550355225618139181015419813933452716248748154997094721 : Int) * 9889376489349025130913587214989836879671313446133180640625 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP3 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (170443477269365550355225618139181015419813933452716248748154997094721) (212271593982536928737561727845955104026700679791102230023986693242583937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (212271593982536928737561727845955104026700679791102230023986693242583937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (212271593982536928737561727845955104026700679791102230023986693242583937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170443477269365550355225618139181015419813933452716248748154997094721 : Int) * 212271593982536928737561727845955104026700679791102230023986693242583937890625 = (170443477269365550355225618139181015419813933452716248748154997094721 : Int) * 212271593982536928737561727845955104026700679791102230023986693242583937890625 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP3 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 3 q11EdgeS003G011082P05LogP3 q11EdgeS003G011082P05LogP4 q11EdgeS003G011082P05LogP3_exact hBridge19
theorem q11EdgeS003G011082P05LogP5_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P05LogP5 := by
  have hBridge1 : q11EdgeS003G011082P05LogP5 = N3.frac (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401) (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP4 = N3.frac (170443477269365550355225618139181015419813933452716248748154997094721) (212271593982536928737561727845955104026700679791102230023986693242583937890625) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (212271593982536928737561727845955104026700679791102230023986693242583937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170443477269365550355225618139181015419813933452716248748154997094721 : Int) * (114260230660432081 : Int) * (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 : Int) = (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401 : Int) * 212271593982536928737561727845955104026700679791102230023986693242583937890625 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP4 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401) (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401 : Int) * 4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 = (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401 : Int) * 4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP4 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 4 q11EdgeS003G011082P05LogP4 q11EdgeS003G011082P05LogP5 q11EdgeS003G011082P05LogP4_exact hBridge19
theorem q11EdgeS003G011082P05LogP6_exact : (q11EdgeS003G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P05LogP6 := by
  have hBridge1 : q11EdgeS003G011082P05LogP6 = N3.frac (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481) (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625) := rfl
  have hBridge2 : q11EdgeS003G011082P05LogP5 = N3.frac (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401) (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625) := rfl
  have hBridge3 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hInt4 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge8 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge10 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge9.trans hBridge8
  have hInt11 : (4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19474911027363820123547948801286939045672152242912857409674309306949802887645544144401 : Int) * (114260230660432081 : Int) * (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 : Int) = (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481 : Int) * 4556326646115286303176031968365429245354311667986304265681475324607742101405295985196724619140625 * 21464608432205603025 := rfl
  have hBridge15 : (q11EdgeS003G011082P05LogP5 * (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481) (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481 : Int) * 97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 = (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481 : Int) * 97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 := rfl
  have hBridge19 : (q11EdgeS003G011082P05LogP5 * (q11EdgeS003G011082P05LogY ^ 2)) = q11EdgeS003G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05LogY ^ 2) 5 q11EdgeS003G011082P05LogP5 q11EdgeS003G011082P05LogP6 q11EdgeS003G011082P05LogP5_exact hBridge19
def q11EdgeS003G011082P05LogPositive : QI := ⟨((57678136121 : Rat) / 68719476736), ((461425088969 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P05LogPositive_exact : logPos q11EdgeS003G011082P05LogArgument q11EdgeS003G011082P05LogK = q11EdgeS003G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P05LogArgument q11EdgeS003G011082P05LogK q11EdgeS003G011082P05LogDown q11EdgeS003G011082P05LogUp q11EdgeS003G011082P05LogY q11EdgeS003G011082P05LogH0 q11EdgeS003G011082P05LogP6 q11EdgeS003G011082P05LogPositive
    q11EdgeS003G011082P05LogDown_exact q11EdgeS003G011082P05LogUp_exact q11EdgeS003G011082P05LogY_exact q11EdgeS003G011082P05LogH0_exact q11EdgeS003G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05LogDown = N3.frac (2485507657) (2147483648) := rfl
  have hBridge5 : q11EdgeS003G011082P05LogUp = N3.frac (1272579920385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P05LogY = N3.frac (338024009) (4632991305) := rfl
  have hBridge7 : q11EdgeS003G011082P05LogH0 = N3.frac (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348) (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125) := rfl
  have hBridge8 : q11EdgeS003G011082P05LogP6 = N3.frac (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481) (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt11 : (0 : Int) * 2147483648 < (2485507657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2485507656 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (4632991305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4632991304 rfl
  have hInt15 : (0 : Int) * 4632991305 ≤ (338024009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338024009 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338024009 : Int) * (39051296903621850907698075823563837629884066100020461082128282485024343776404976887066233715508348 : Int) * (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) = (13200275936011544663820392551467025063078470228349911237009480297872411145894609894918468569047097263927132 : Int) * 4632991305 * 38981905750097449482728273507126450210253555381660603161941511110532904645356421206683088408203125 := rfl
  have hBridge21 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0) = N3.frac (13200275936011544663820392551467025063078470228349911237009480297872411145894609894918468569047097263927132) (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13200275936011544663820392551467025063078470228349911237009480297872411145894609894918468569047097263927132 : Int) * (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) = (26400551872023089327640785102934050126156940456699822474018960595744822291789219789836937138094194527854264 : Int) * 1 * 180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) = N3.frac (26400551872023089327640785102934050126156940456699822474018960595744822291789219789836937138094194527854264) (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (453105471754720398835391767737494721472104704616054228699601702333783307422095276303056260058544176636269488438313209228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (338024009 : Int) * (2225207826077982398086952714367718881469869251923652507122346727230698704223570116041967381894116928481 : Int) * (453105471754720398835391767737494721472104704616054228699601702333783307422095276303056260058544176636269488438313209228515625 : Int) = (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 4632991305 * 97799767348089248968575771531152209117324191614483124677394943294369793215507723967778148044364649770537285400390625 := rfl
  have hBridge31 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) = N3.frac (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329) (453105471754720398835391767737494721472104704616054228699601702333783307422095276303056260058544176636269488438313209228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4632991305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (338024009 : Int) * (338024009 : Int) * (21464608432205603025 : Int) = (114260230660432081 : Int) * 4632991305 * 4632991305 := rfl
  have hBridge36 : (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) = N3.frac (114260230660432081) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G011082P05LogY ^ 2) = (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogY) := pow_two q11EdgeS003G011082P05LogY
  have hBridge38 : (q11EdgeS003G011082P05LogY ^ 2) = N3.frac (114260230660432081) (21464608432205603025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 21464608432205603025 - (114260230660432081 : Int) * 1) * (21464608432205603025 : Int) = (21350348201545170944 : Int) * 1 * 21464608432205603025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2)) = N3.frac (21350348201545170944) (21464608432205603025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (453105471754720398835391767737494721472104704616054228699601702333783307422095276303056260058544176636269488438313209228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21464608432205603025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (450693504358263290328322992978026334346078581216382425910333643953145779690617267361661907194301869506380138597580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21350348201545170944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 21464608432205603025 * (450693504358263290328322992978026334346078581216382425910333643953145779690617267361661907194301869506380138597580800000000000 : Int) = (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 453105471754720398835391767737494721472104704616054228699601702333783307422095276303056260058544176636269488438313209228515625 * (21350348201545170944 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))) = N3.frac (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329) (450693504358263290328322992978026334346078581216382425910333643953145779690617267361661907194301869506380138597580800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (450693504358263290328322992978026334346078581216382425910333643953145779690617267361661907194301869506380138597580800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * (225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 : Int) = (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 1 * 450693504358263290328322992978026334346078581216382425910333643953145779690617267361661907194301869506380138597580800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2)))) = N3.frac (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329) (225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G011082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G011082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1272579920385 : Int) * 2147483648 - (2485507657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge70 : (q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272579920384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2485507657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 2147483648 * (1272579920384 : Int) = (1 : Int) * 1099511627776 * (2485507657 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) / q11EdgeS003G011082P05LogDown) = N3.frac (1) (1272579920384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26400551872023089327640785102934050126156940456699822474018960595744822291789219789836937138094194527854264 : Int) * 225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 - (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125) * (17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000 : Int) = (2536474388312858808221115250492932196182571566367524164684216568794553301379559083965017093658763000214769619360959179926548139 : Int) * 180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 * 225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) = N3.frac (2536474388312858808221115250492932196182571566367524164684216568794553301379559083965017093658763000214769619360959179926548139) (17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G011082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2536474388312858808221115250492932196182571566367524164684216568794553301379559083965017093658763000214769619360959179926548139 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000) * (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Int) = (142224182268099670889275032858013761500039199747662735816083631678012054994686370992147403927365678949331214289398956825790552450105939 : Int) * 17351699917793136677640435229654013872324025376830723397547845292196112518088764793423983426980621975995635336006860800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogK : Rat) * L2.lo)) = N3.frac (142224182268099670889275032858013761500039199747662735816083631678012054994686370992147403927365678949331214289398956825790552450105939) (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26400551872023089327640785102934050126156940456699822474018960595744822291789219789836937138094194527854264 : Int) * 225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 + (752173670229054356832785687104008236499441017241063982380396694226550243872756402917101026675083417679913900329 : Int) * 180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125) * (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) = (507294877662594928593266104972776889035677116727189015720174338529567976494093994540514699628962446754575516441456377333439761 : Int) * 180602830392530986356156838836178699359620143928569530910330527893659841138330408076480356485751368798828125 * 225346752179131645164161496489013167173039290608191212955166821976572889845308633680830953597150934753190069298790400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) = N3.frac (507294877662594928593266104972776889035677116727189015720174338529567976494093994540514699628962446754575516441456377333439761) (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272579920384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((507294877662594928593266104972776889035677116727189015720174338529567976494093994540514699628962446754575516441456377333439761 : Int) * 1272579920384 + (1 : Int) * 3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000) * (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) = (507294877665321940019402276403088155629205699515568883669550968161559139202173355107287809251062976669042122914426617333439761 : Int) * 3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 * 1272579920384 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) / q11EdgeS003G011082P05LogDown)) = N3.frac (507294877665321940019402276403088155629205699515568883669550968161559139202173355107287809251062976669042122914426617333439761) (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G011082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((507294877665321940019402276403088155629205699515568883669550968161559139202173355107287809251062976669042122914426617333439761 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000) * (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Int) = (142224182268233956942920031211922957971143666216803109522488536925961987787936913344331174094500841526712708221412184645289051486590381 : Int) * 3470339983558627335528087045930802774464805075366144679509569058439222503617752958684796685396124395199127067201372160000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) / q11EdgeS003G011082P05LogDown)) + ((q11EdgeS003G011082P05LogK : Rat) * L2.hi)) = N3.frac (142224182268233956942920031211922957971143666216803109522488536925961987787936913344331174094500841526712708221412184645289051486590381) (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (922850177936 : Int) * 169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 ≤ (142224182268099670889275032858013761500039199747662735816083631678012054994686370992147403927365678949331214289398956825790552450105939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143621150723122796134954539690575892439065655683285506775610887871591157074944929748478814312041879266016627029604382458286013534961664 rfl
  have hInt114 : (142224182268099670889275032858013761500039199747662735816083631678012054994686370992147403927365678949331214289398956825790552450105939 : Int) * 1099511627776 < ((922850177936 : Int)+1) * 169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25829043786575804232627835599014086782848654637327026403567288810011504234515663937302273842065757218315749298587617541713986465038335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogK : Rat) * L2.lo))) = N3.frac (922850177936) 1099511627776 := root129_rdn_cert (922850177936 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((922850177938 : Int)-1) * 169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 < (142224182268233956942920031211922957971143666216803109522488536925961987787936913344331174094500841526712708221412184645289051486590381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121820033644251593914913309241252789245694910732880659720908203646694783609889340818147910221060195708215047282134170052062449454022655 rfl
  have hInt118 : (142224182268233956942920031211922957971143666216803109522488536925961987787936913344331174094500841526712708221412184645289051486590381 : Int) * 1099511627776 ≤ (922850177938 : Int) * 169450194509698600367582375289589979221914310320612533179178176681602661309460593685781088154107636484332376328192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47630160865447006452669066048337189976219399587731873458269973034907877699571252867633177933047440776117329046057829947937550545977344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) / q11EdgeS003G011082P05LogDown)) + ((q11EdgeS003G011082P05LogK : Rat) * L2.hi))) = N3.frac (922850177938) 1099511627776 := root129_rup_cert (922850177938 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G011082P05LogPositive.lo = N3.frac (57678136121) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G011082P05LogPositive.hi = N3.frac (461425088969) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (922850177936 : Int) * 68719476736 = (57678136121 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogK : Rat) * L2.lo))) = q11EdgeS003G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (922850177938 : Int) * 549755813888 = (461425088969 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082P05LogY * q11EdgeS003G011082P05LogP6) / ((1 : Rat) - (q11EdgeS003G011082P05LogY ^ 2))))) + ((q11EdgeS003G011082P05LogUp - q11EdgeS003G011082P05LogDown) / q11EdgeS003G011082P05LogDown)) + ((q11EdgeS003G011082P05LogK : Rat) * L2.hi))) = q11EdgeS003G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G011082P05LogValue : QI := ⟨((57678136121 : Rat) / 68719476736), ((461425088969 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P05LogValue_exact : logI q11EdgeS003G011082P05LogArgument = q11EdgeS003G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P05LogArgument q11EdgeS003G011082P05LogK q11EdgeS003G011082P05LogPositive q11EdgeS003G011082P05LogValue q11EdgeS003G011082P05LogK_exact q11EdgeS003G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05LogArgument = N3.frac (226067913304212605850389553222771049049) (97661567404735522966513255564506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97661567404735522966513255564506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97661567404735522966513255564506249999 rfl
  have hInt7 : (0 : Int) * 97661567404735522966513255564506250000 < (226067913304212605850389553222771049049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226067913304212605850389553222771049048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P05LogPositive.lo = N3.frac (57678136121) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G011082P05LogPositive.hi = N3.frac (461425088969) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082P05LogValue.lo = N3.frac (57678136121) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G011082P05LogValue.hi = N3.frac (461425088969) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57678136121 : Int) * 68719476736 = (57678136121 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G011082P05LogPositive.lo = q11EdgeS003G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (461425088969 : Int) * 549755813888 = (461425088969 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082P05LogPositive.hi = q11EdgeS003G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P05AtanMagnitude : Rat := ((14835374003374371493 : Rat) / 2445320323437500000)
def q11EdgeS003G011082P05AtanReduced : Rat := ((2445320323437500000 : Rat) / 14835374003374371493)
def q11EdgeS003G011082P05AtanRatio : Rat := ((-5054092709624371493 : Rat) / 61786816336934985972)
def q11EdgeS003G011082P05AtanDown : Rat := ((-22484706413 : Rat) / 274877906944)
def q11EdgeS003G011082P05AtanUp : Rat := ((-89938825651 : Rat) / 1099511627776)
def q11EdgeS003G011082P05AtanIndex : Nat := 1
theorem q11EdgeS003G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P05AtanArgument = q11EdgeS003G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P05AtanArgument = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt5 : (0 : Int) * 2445320323437500000 ≤ (14835374003374371493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14835374003374371493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P05AtanMagnitude = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hInt8 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14835374003374371493 : Int) * 2445320323437500000 = (14835374003374371493 : Int) * 2445320323437500000 := rfl
  have hBridge11 : q11EdgeS003G011082P05AtanArgument = q11EdgeS003G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P05AtanMagnitude = q11EdgeS003G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P05AtanMagnitude = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt5 : (1 : Int) * 2445320323437500000 < (14835374003374371493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12390053679936871492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2445320323437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2445320323437500000 * (14835374003374371493 : Int) = (2445320323437500000 : Int) * 1 * (14835374003374371493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P05AtanMagnitude) = N3.frac (2445320323437500000) (14835374003374371493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P05AtanReduced = N3.frac (2445320323437500000) (14835374003374371493) := rfl
  have hInt14 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2445320323437500000 : Int) * 14835374003374371493 = (2445320323437500000 : Int) * 14835374003374371493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P05AtanMagnitude) = q11EdgeS003G011082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P05AtanIndex_exact : atIdx q11EdgeS003G011082P05AtanReduced = q11EdgeS003G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P05AtanReduced = N3.frac (2445320323437500000) (14835374003374371493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14835374003374371493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14835374003374371492 rfl
  have hInt12 : (1 : Int) * 14835374003374371493 ≤ (2445320323437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4727188584125628507 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14835374003374371493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14835374003374371492 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2445320323437500000 : Int) * 8 < (3 : Int) * 14835374003374371493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24943559422623114478 rfl
  have hBridge25 : q11EdgeS003G011082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P05AtanIndex]
theorem q11EdgeS003G011082P05AtanRatio_exact : (q11EdgeS003G011082P05AtanReduced - (q11EdgeS003G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P05AtanReduced * ((q11EdgeS003G011082P05AtanIndex : Rat) / 4)) = q11EdgeS003G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P05AtanReduced = N3.frac (2445320323437500000) (14835374003374371493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59341496013497485972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2445320323437500000 : Int) * 4 - (1 : Int) * 14835374003374371493) * (59341496013497485972 : Int) = (-5054092709624371493 : Int) * 14835374003374371493 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P05AtanReduced - ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5054092709624371493) (59341496013497485972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2445320323437500000 : Int) * (1 : Int) * (14835374003374371493 : Int) = (611330080859375000 : Int) * 14835374003374371493 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P05AtanReduced * ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (611330080859375000) (14835374003374371493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14835374003374371493 + (611330080859375000 : Int) * 1) * (14835374003374371493 : Int) = (15446704084233746493 : Int) * 1 * 14835374003374371493 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P05AtanReduced * ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15446704084233746493) (14835374003374371493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59341496013497485972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14835374003374371493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61786816336934985972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15446704084233746493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5054092709624371493 : Int) * 14835374003374371493 * (61786816336934985972 : Int) = (-5054092709624371493 : Int) * 59341496013497485972 * (15446704084233746493 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P05AtanReduced - ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P05AtanReduced * ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5054092709624371493) (61786816336934985972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P05AtanRatio = N3.frac (-5054092709624371493) (61786816336934985972) := rfl
  have hInt35 : (61786816336934985972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61786816336934985972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5054092709624371493 : Int) * 61786816336934985972 = (-5054092709624371493 : Int) * 61786816336934985972 := rfl
  have hBridge38 : ((q11EdgeS003G011082P05AtanReduced - ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P05AtanReduced * ((q11EdgeS003G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P05AtanDown_exact : rdn q11EdgeS003G011082P05AtanRatio = q11EdgeS003G011082P05AtanDown := by
  have hBridge1 : q11EdgeS003G011082P05AtanRatio = N3.frac (-5054092709624371493) (61786816336934985972) := rfl
  have hInt2 : 0 < (61786816336934985972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-89938825652 : Int) * 61786816336934985972 ≤ (-5054092709624371493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29833789605412364176 rfl
  have hInt4 : (-5054092709624371493 : Int) * 1099511627776 < ((-89938825652 : Int)+1) * 61786816336934985972 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31953026731522621795 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P05AtanRatio) = N3.frac (-89938825652) 1099511627776 := root129_rdn_cert (-89938825652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89938825652 : Int) * 274877906944 = (-22484706413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P05AtanRatio) = q11EdgeS003G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P05AtanUp_exact : rup q11EdgeS003G011082P05AtanRatio = q11EdgeS003G011082P05AtanUp := by
  have hBridge1 : q11EdgeS003G011082P05AtanRatio = N3.frac (-5054092709624371493) (61786816336934985972) := rfl
  have hInt2 : 0 < (61786816336934985972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-89938825651 : Int)-1) * 61786816336934985972 < (-5054092709624371493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29833789605412364175 rfl
  have hInt4 : (-5054092709624371493 : Int) * 1099511627776 ≤ (-89938825651 : Int) * 61786816336934985972 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31953026731522621796 rfl
  have hBridge5 : (rup q11EdgeS003G011082P05AtanRatio) = N3.frac (-89938825651) 1099511627776 := root129_rup_cert (-89938825651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P05AtanUp = N3.frac (-89938825651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-89938825651 : Int) * 1099511627776 = (-89938825651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P05AtanRatio) = q11EdgeS003G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P05AtanH0 : Rat := ((8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G011082P05AtanH1 : Rat := ((37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G011082P05AtanH2 : Rat := ((297510589868368032310669859782937717995070269974002139720302633091204253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G011082P05AtanH3 : Rat := ((562264851315192471670790117661784692123499826479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G011082P05AtanH4 : Rat := ((826586442782748327671375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P05AtanP1 : Rat := ((505562022478803326569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G011082P05AtanP2 : Rat := ((255592958572858040070352550569540461311761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G011082P05AtanP3 : Rat := ((129218093067435103869221494058276427236896431982456012203478009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G011082P05AtanP4 : Rat := ((65327760472026726279494207079072510876200254465218218704173799752313528420836921121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G011082P05AtanP5 : Rat := ((33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G011082P05AtanP6 : Rat := ((16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G011082P05AtanH6_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 6 0 = q11EdgeS003G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P05AtanH5_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 5 1 = q11EdgeS003G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-505562022478803326569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH6)) = q11EdgeS003G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 5 0 q11EdgeS003G011082P05AtanH6 q11EdgeS003G011082P05AtanH5 q11EdgeS003G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93bdfe4f0a9b2ff7 : q11EdgeS003G011082P05AtanH4 = N3.frac (826586442782748327671375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanH4_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 4 2 = q11EdgeS003G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH4 = N3.frac (826586442782748327671375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93bdfe4f0a9b2ff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-505562022478803326569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-505562022478803326569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH5) = N3.frac (-505562022478803326569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-505562022478803326569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826586442782748327671375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH5)) = N3.frac (826586442782748327671375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826586442782748327671375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826586442782748327671375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH5)) = q11EdgeS003G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 4 1 q11EdgeS003G011082P05AtanH5 q11EdgeS003G011082P05AtanH4 q11EdgeS003G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a98a2e8efba99202 : q11EdgeS003G011082P05AtanH3 = N3.frac (562264851315192471670790117661784692123499826479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanH3_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 3 3 = q11EdgeS003G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH3 = N3.frac (562264851315192471670790117661784692123499826479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a98a2e8efba99202
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH4 = N3.frac (826586442782748327671375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93bdfe4f0a9b2ff7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505562022478803326569 : Int) * (826586442782748327671375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-417890713766805889755875177173625983438262375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH4) = N3.frac (-417890713766805889755875177173625983438262375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-417890713766805889755875177173625983438262375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562264851315192471670790117661784692123499826479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH4)) = N3.frac (562264851315192471670790117661784692123499826479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562264851315192471670790117661784692123499826479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562264851315192471670790117661784692123499826479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH4)) = q11EdgeS003G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 3 2 q11EdgeS003G011082P05AtanH4 q11EdgeS003G011082P05AtanH3 q11EdgeS003G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7e56feec735bcfa : q11EdgeS003G011082P05AtanH2 = N3.frac (297510589868368032310669859782937717995070269974002139720302633091204253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanH2_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 2 4 = q11EdgeS003G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH2 = N3.frac (297510589868368032310669859782937717995070269974002139720302633091204253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a7e56feec735bcfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH3 = N3.frac (562264851315192471670790117661784692123499826479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a98a2e8efba99202
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-505562022478803326569 : Int) * (562264851315192471670790117661784692123499826479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-284259755399652346519600700387189382843677476625545590034839470420551 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH3) = N3.frac (-284259755399652346519600700387189382843677476625545590034839470420551) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-284259755399652346519600700387189382843677476625545590034839470420551 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297510589868368032310669859782937717995070269974002139720302633091204253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH3)) = N3.frac (297510589868368032310669859782937717995070269974002139720302633091204253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297510589868368032310669859782937717995070269974002139720302633091204253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297510589868368032310669859782937717995070269974002139720302633091204253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH3)) = q11EdgeS003G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 2 3 q11EdgeS003G011082P05AtanH3 q11EdgeS003G011082P05AtanH2 q11EdgeS003G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d211bb330cc9035 : q11EdgeS003G011082P05AtanH1 = N3.frac (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanH1_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 1 5 = q11EdgeS003G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH1 = N3.frac (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d211bb330cc9035
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH2 = N3.frac (297510589868368032310669859782937717995070269974002139720302633091204253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a7e56feec735bcfa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-505562022478803326569 : Int) * (297510589868368032310669859782937717995070269974002139720302633091204253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-150410055522713916373623628183844078346448879363523667595787855281918160513158021910640697957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH2) = N3.frac (-150410055522713916373623628183844078346448879363523667595787855281918160513158021910640697957) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-150410055522713916373623628183844078346448879363523667595787855281918160513158021910640697957 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH2)) = N3.frac (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH2)) = q11EdgeS003G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 1 4 q11EdgeS003G011082P05AtanH2 q11EdgeS003G011082P05AtanH1 q11EdgeS003G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21a152358b1579db : q11EdgeS003G011082P05AtanH0 = N3.frac (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanH0_exact : hsum (-q11EdgeS003G011082P05AtanDown ^ 2) 0 6 = q11EdgeS003G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge8 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (-505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P05AtanH0 = N3.frac (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_21a152358b1579db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P05AtanH1 = N3.frac (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8d211bb330cc9035
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-505562022478803326569 : Int) * (37494014787138588957867252693621464337884687035582978244160087648787048259113304308358542810523 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-18955549946635943634275473909227785586476756473186705595262180858954210628906750497580846777389240807153811058685587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH1) = N3.frac (-18955549946635943634275473909227785586476756473186705595262180858954210628906750497580846777389240807153811058685587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-18955549946635943634275473909227785586476756473186705595262180858954210628906750497580846777389240807153811058685587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH1)) = N3.frac (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P05AtanDown ^ 2)) * q11EdgeS003G011082P05AtanH1)) = q11EdgeS003G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P05AtanDown ^ 2) 0 5 q11EdgeS003G011082P05AtanH1 q11EdgeS003G011082P05AtanH0 q11EdgeS003G011082P05AtanH1_exact hBridge33
theorem q11EdgeS003G011082P05AtanP0_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3fbfaad8bef0b5d4 : q11EdgeS003G011082P05AtanP1 = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP1_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP1 = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fbfaad8bef0b5d4
  have hBridge2 : q11EdgeS003G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP0 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505562022478803326569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (505562022478803326569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP0 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 0 q11EdgeS003G011082P05AtanP0 q11EdgeS003G011082P05AtanP1 q11EdgeS003G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4409b7ca2ff5f4d7 : q11EdgeS003G011082P05AtanP2 = N3.frac (255592958572858040070352550569540461311761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP2_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP2 = N3.frac (255592958572858040070352550569540461311761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4409b7ca2ff5f4d7
  have hBridge2 : q11EdgeS003G011082P05AtanP1 = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3fbfaad8bef0b5d4
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505562022478803326569 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (255592958572858040070352550569540461311761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP1 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (255592958572858040070352550569540461311761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255592958572858040070352550569540461311761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (255592958572858040070352550569540461311761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP1 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 1 q11EdgeS003G011082P05AtanP1 q11EdgeS003G011082P05AtanP2 q11EdgeS003G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_503b293acb2b7be4 : q11EdgeS003G011082P05AtanP3 = N3.frac (129218093067435103869221494058276427236896431982456012203478009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP3_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP3 = N3.frac (129218093067435103869221494058276427236896431982456012203478009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_503b293acb2b7be4
  have hBridge2 : q11EdgeS003G011082P05AtanP2 = N3.frac (255592958572858040070352550569540461311761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4409b7ca2ff5f4d7
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255592958572858040070352550569540461311761 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (129218093067435103869221494058276427236896431982456012203478009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP2 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (129218093067435103869221494058276427236896431982456012203478009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129218093067435103869221494058276427236896431982456012203478009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (129218093067435103869221494058276427236896431982456012203478009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP2 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 2 q11EdgeS003G011082P05AtanP2 q11EdgeS003G011082P05AtanP3 q11EdgeS003G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3be47f4ee20510ef : q11EdgeS003G011082P05AtanP4 = N3.frac (65327760472026726279494207079072510876200254465218218704173799752313528420836921121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP4_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP4 = N3.frac (65327760472026726279494207079072510876200254465218218704173799752313528420836921121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3be47f4ee20510ef
  have hBridge2 : q11EdgeS003G011082P05AtanP3 = N3.frac (129218093067435103869221494058276427236896431982456012203478009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_503b293acb2b7be4
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129218093067435103869221494058276427236896431982456012203478009 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (65327760472026726279494207079072510876200254465218218704173799752313528420836921121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP3 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (65327760472026726279494207079072510876200254465218218704173799752313528420836921121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65327760472026726279494207079072510876200254465218218704173799752313528420836921121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (65327760472026726279494207079072510876200254465218218704173799752313528420836921121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP3 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 3 q11EdgeS003G011082P05AtanP3 q11EdgeS003G011082P05AtanP4 q11EdgeS003G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e6c057cbb653096 : q11EdgeS003G011082P05AtanP5 = N3.frac (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP5_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP5 = N3.frac (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e6c057cbb653096
  have hBridge2 : q11EdgeS003G011082P05AtanP4 = N3.frac (65327760472026726279494207079072510876200254465218218704173799752313528420836921121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3be47f4ee20510ef
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65327760472026726279494207079072510876200254465218218704173799752313528420836921121 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP4 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP4 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 4 q11EdgeS003G011082P05AtanP4 q11EdgeS003G011082P05AtanP5 q11EdgeS003G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7dcbb946af7d6d80 : q11EdgeS003G011082P05AtanP6 = N3.frac (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanP6_exact : (q11EdgeS003G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P05AtanP6 = N3.frac (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7dcbb946af7d6d80
  have hBridge2 : q11EdgeS003G011082P05AtanP5 = N3.frac (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2e6c057cbb653096
  have hBridge3 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22484706413 : Int) * (-22484706413 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505562022478803326569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P05AtanDown ^ 2) = (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanDown) := pow_two q11EdgeS003G011082P05AtanDown
  have hBridge10 : (q11EdgeS003G011082P05AtanDown ^ 2) = N3.frac (505562022478803326569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33027234708248655207210850680279251683413659355038366087871105264265718452533366435945909869790656563849 : Int) * (505562022478803326569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P05AtanP5 * (q11EdgeS003G011082P05AtanDown ^ 2)) = N3.frac (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P05AtanP5 * (q11EdgeS003G011082P05AtanDown ^ 2)) = q11EdgeS003G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P05AtanDown ^ 2) 5 q11EdgeS003G011082P05AtanP5 q11EdgeS003G011082P05AtanP6 q11EdgeS003G011082P05AtanP5_exact hBridge19
def q11EdgeS003G011082P05AtanSeries : QI := ⟨((-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169 : Rat) / (3465 * 2 ^ 494)), ((-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS003G011082P05AtanShifted : QI := ⟨((2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207 : Rat) / (330448150634765625 * 2 ^ 494)), ((2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS003G011082P05AtanPositive : QI := ⟨((23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Rat) / (330448150634765625 * 2 ^ 494)), ((23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Rat) / (330448150634765625 * 2 ^ 494))⟩
def q11EdgeS003G011082P05AtanValue : QI := ⟨((1547490969363 : Rat) / 1099511627776), ((1547490969365 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_54811c24050eac62 : q11EdgeS003G011082P05AtanSeries.lo = N3.frac (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a5f1e6fb8b4494b : q11EdgeS003G011082P05AtanSeries.hi = N3.frac (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanSeries_exact : atser q11EdgeS003G011082P05AtanRatio = q11EdgeS003G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P05AtanRatio q11EdgeS003G011082P05AtanDown q11EdgeS003G011082P05AtanUp q11EdgeS003G011082P05AtanH0 q11EdgeS003G011082P05AtanP6 q11EdgeS003G011082P05AtanSeries
    q11EdgeS003G011082P05AtanDown_exact q11EdgeS003G011082P05AtanUp_exact q11EdgeS003G011082P05AtanH0_exact q11EdgeS003G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05AtanDown = N3.frac (-22484706413) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G011082P05AtanUp = N3.frac (-89938825651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P05AtanH0 = N3.frac (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_21a152358b1579db
  have hBridge7 : q11EdgeS003G011082P05AtanP6 = N3.frac (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7dcbb946af7d6d80
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22484706413 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22484706412 rfl
  have hBridge11 : q11EdgeS003G011082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22484706413 : Int) * (8514041416960043460774904147778123579076104279286986588432290109498009910510957922536821189046125302655031563092134253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-191435721648469096167244201241007074939558994503540850412368505041306375645603291707636820617979698945409154113375125148286064489 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) = N3.frac (-191435721648469096167244201241007074939558994503540850412368505041306375645603291707636820617979698945409154113375125148286064489) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P05AtanDown) = N3.frac (22484706413) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22484706413) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22484706413 : Int) * (16697315575984320051022938947495313307623555837840865587846102366272144729970673596043490451400274152932288545083516146604081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (375434238611219429838679962562855341415367607736964098556514272731973767513235757906888841179504009076394771004405775122137828232671453 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) = N3.frac (375434238611219429838679962562855341415367607736964098556514272731973767513235757906888841179504009076394771004405775122137828232671453) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (375434238611219429838679962562855341415367607736964098556514272731973767513235757906888841179504009076394771004405775122137828232671453 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (28879556816247648449129227889450410878105200595151084504347251748613366731787365992837603167654154544338059308031213470933679094820881 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat)) = N3.frac (28879556816247648449129227889450410878105200595151084504347251748613366731787365992837603167654154544338059308031213470933679094820881) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-191435721648469096167244201241007074939558994503540850412368505041306375645603291707636820617979698945409154113375125148286064489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (28879556816247648449129227889450410878105200595151084504347251748613366731787365992837603167654154544338059308031213470933679094820881 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) - (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat))) = N3.frac (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-191435721648469096167244201241007074939558994503540850412368505041306375645603291707636820617979698945409154113375125148286064489 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (28879556816247648449129227889450410878105200595151084504347251748613366731787365992837603167654154544338059308031213470933679094820881 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-14464474168586994418976584706330278528234771015753574731306747061092880950850211563233723791901998089348734658036827205582931252836299789820740318308839 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) + (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat))) = N3.frac (-14464474168586994418976584706330278528234771015753574731306747061092880950850211563233723791901998089348734658036827205582931252836299789820740318308839) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-89938825651 : Int) * 274877906944 - (-22484706413 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G011082P05AtanUp - q11EdgeS003G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-14464474168586994418976584706330278528234771015753574731306747061092880950850211563233723791901998089348734658036827205582931252836299789820740318308839 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) + (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P05AtanUp - q11EdgeS003G011082P05AtanDown)) = N3.frac (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P05AtanSeries.lo = N3.frac (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54811c24050eac62
  have hBridge53 : q11EdgeS003G011082P05AtanSeries.hi = N3.frac (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a5f1e6fb8b4494b
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) - (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat))) = q11EdgeS003G011082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P05AtanDown * q11EdgeS003G011082P05AtanH0) + (((-q11EdgeS003G011082P05AtanDown) * q11EdgeS003G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P05AtanUp - q11EdgeS003G011082P05AtanDown)) = q11EdgeS003G011082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b951041b9be2c701 : q11EdgeS003G011082P05AtanShifted.lo = N3.frac (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d314498ab69dc61 : q11EdgeS003G011082P05AtanShifted.hi = N3.frac (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanShifted_exact : atanS q11EdgeS003G011082P05AtanReduced = q11EdgeS003G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P05AtanReduced q11EdgeS003G011082P05AtanRatio q11EdgeS003G011082P05AtanIndex q11EdgeS003G011082P05AtanSeries q11EdgeS003G011082P05AtanShifted
    q11EdgeS003G011082P05AtanIndex_exact q11EdgeS003G011082P05AtanRatio_exact q11EdgeS003G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P05AtanSeries.lo = N3.frac (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54811c24050eac62
  have hBridge9 : q11EdgeS003G011082P05AtanSeries.hi = N3.frac (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a5f1e6fb8b4494b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-14464474168587194554305321302534030993784044907100960000346871458108496077304829453865175078348328453938686501327819468333935909145653360216867427014169 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P05AtanSeries.lo) = N3.frac (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (-14464474168425810663476790922282060480597527130215311223160727408044857684279912994701696668425181961942450449738072508791525665217759156563578732194279 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P05AtanSeries.hi) = N3.frac (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P05AtanShifted.lo = N3.frac (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b951041b9be2c701
  have hBridge21 : q11EdgeS003G011082P05AtanShifted.hi = N3.frac (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d314498ab69dc61
  have hInt22 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P05AtanSeries.lo) = q11EdgeS003G011082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P05AtanSeries.hi) = q11EdgeS003G011082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3e04c2f7937681ef : q11EdgeS003G011082P05AtanPositive.lo = N3.frac (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c82255aaffc02bd : q11EdgeS003G011082P05AtanPositive.hi = N3.frac (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P05AtanPositive_exact : atanP q11EdgeS003G011082P05AtanMagnitude = q11EdgeS003G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P05AtanMagnitude q11EdgeS003G011082P05AtanReduced q11EdgeS003G011082P05AtanShifted q11EdgeS003G011082P05AtanPositive
    q11EdgeS003G011082P05AtanReduced_exact q11EdgeS003G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05AtanMagnitude = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt7 : (1 : Int) * 2445320323437500000 < (14835374003374371493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12390053679936871492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P05AtanShifted.lo = N3.frac (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b951041b9be2c701
  have hBridge24 : q11EdgeS003G011082P05AtanShifted.hi = N3.frac (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d314498ab69dc61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2761028358110410121777821413329405299314609856761341428998770121287246314610592219505191943544195715540178375816333428402173812839903689837324344869737624061819117769 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P05AtanShifted.hi) = N3.frac (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) - (2761028358095019354567530770875904110554912565029958844628433367288324061739922463320124013554849196199454370949312700380656565383011526790272390516381343475904913207 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) = (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P05AtanShifted.lo) = N3.frac (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P05AtanPositive.lo = N3.frac (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e04c2f7937681ef
  have hBridge46 : q11EdgeS003G011082P05AtanPositive.hi = N3.frac (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c82255aaffc02bd
  have hInt47 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P05AtanShifted.hi) = q11EdgeS003G011082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) = (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P05AtanShifted.lo) = q11EdgeS003G011082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P05AtanValue_exact : atanI q11EdgeS003G011082P05AtanArgument = q11EdgeS003G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P05AtanArgument q11EdgeS003G011082P05AtanMagnitude q11EdgeS003G011082P05AtanPositive q11EdgeS003G011082P05AtanValue
    q11EdgeS003G011082P05AtanMagnitude_exact q11EdgeS003G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05AtanArgument = N3.frac (14835374003374371493) (2445320323437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2445320323437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2445320323437499999 rfl
  have hInt7 : (0 : Int) * 2445320323437500000 ≤ (14835374003374371493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14835374003374371493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P05AtanPositive.lo = N3.frac (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e04c2f7937681ef
  have hBridge10 : q11EdgeS003G011082P05AtanPositive.hi = N3.frac (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953) (((330448150634765625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c82255aaffc02bd
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1547490969363 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) ≤ (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6085066426718885085221476715322147410099618226530768958375421012637402628228201459132555401111883411787055483394331628064293677583339700843427453670588115629046235136 rfl
  have hInt13 : (23787537197494764055159255068005343400865619016101720363447997161511201150122235430859131300756847565059806409866378143523050454060255264983748485709422809651796877111 : Int) * 1099511627776 < ((1547490969363 : Int)+1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10816275333976291604992952036604917042117401405241301413072983464084336551475685843550039360005303588320445010880158916205592628242807031322659202329411884370953764863 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P05AtanPositive.lo) = N3.frac (1547490969363) 1099511627776 := root129_rdn_cert (1547490969363 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1547490969365 : Int)-1) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) < (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6106052267047968131619148306968879932040322942237324122267386247039136683893222492580839008071002255671902829482766565613254286135397785664944083290887378286074134527 rfl
  have hInt17 : (23787537197510154822454052419262320473076388451592738270079419013668983754850147209427807926644713520913943388538984806545105203988519880752149871591909823898541514953 : Int) * 1099511627776 ≤ (1547490969365 : Int) * ((330448150634765625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10795289493647208558595280444958184520176696689534746249181018229682602495810664810101755753046184744435597664791723978656632019690748946501142572709112621713925865472 rfl
  have hBridge18 : (rup q11EdgeS003G011082P05AtanPositive.hi) = N3.frac (1547490969365) 1099511627776 := root129_rup_cert (1547490969365 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P05AtanValue.lo = N3.frac (1547490969363) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082P05AtanValue.hi = N3.frac (1547490969365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1547490969363 : Int) * 1099511627776 = (1547490969363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P05AtanPositive.lo) = q11EdgeS003G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1547490969365 : Int) * 1099511627776 = (1547490969365 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P05AtanPositive.hi) = q11EdgeS003G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P05 : EV := ⟨⟨((-574976621487 : Rat) / 1099511627776), ((-143744155371 : Rat) / 274877906944)⟩, ⟨((57678136121 : Rat) / 137438953472), ((461425088969 : Rat) / 1099511627776)⟩, ⟨((1547490969363 : Rat) / 1099511627776), ((1547490969365 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082P05AtU_exact : edge q11EdgeS003G011082P05U q11EdgeS003G011082Y = q11EdgeS003G011082P05 := by
  refine q11Edge082_exact q11EdgeS003G011082P05U q11EdgeS003G011082Y q11EdgeS003G011082P05LogArgument q11EdgeS003G011082P05AtanArgument q11EdgeS003G011082P05LogValue q11EdgeS003G011082P05AtanValue q11EdgeS003G011082P05
    q11EdgeS003G011082P05LogArgument_exact q11EdgeS003G011082P05AtanArgument_exact q11EdgeS003G011082P05LogValue_exact q11EdgeS003G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P05U = N3.frac (14835374003374371493) (9882386726127222500) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (9882386726127222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9882386726127222499 rfl
  have hInt18 : (0 : Int) * 9882386726127222500 ≤ (14835374003374371493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14835374003374371493 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P05LogValue.lo = N3.frac (57678136121) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G011082P05LogValue.hi = N3.frac (461425088969) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (57678136121 : Int) * (137438953472 : Int) = (57678136121 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) = N3.frac (57678136121) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (461425088969 : Int) * (1099511627776 : Int) = (461425088969 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) = N3.frac (461425088969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P05AtanValue.lo = N3.frac (1547490969363) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082P05AtanValue.hi = N3.frac (1547490969365) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((57678136121 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79760817351 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79760817351) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14835374003374371493 : Int) * (-79760817351 : Int) * (1358224889444509739930091520000 : Int) = (-1183281556216916902327594175043 : Int) * 9882386726127222500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1183281556216916902327594175043) (1358224889444509739930091520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1547490969363 : Int) * (543289955777803895972036608 : Int) = (189205555885967078167265625 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.lo) = N3.frac (189205555885967078167265625) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1183281556216916902327594175043 : Int) * 543289955777803895972036608 + (189205555885967078167265625 : Int) * 1358224889444509739930091520000) * (1358224889444509739930091520000 : Int) = (-710267666501999206909430112543 : Int) * 1358224889444509739930091520000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.lo)) = N3.frac (-710267666501999206909430112543) (1358224889444509739930091520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((461425088969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-638086538807 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-638086538807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9882386726127222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14835374003374371493 : Int) * (-638086538807 : Int) * (10865799115556077919440732160000 : Int) = (-9466252449720499844617379028851 : Int) * 9882386726127222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9466252449720499844617379028851) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1547490969365 : Int) * (543289955777803895972036608 : Int) = (189205555886211610199609375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.hi) = N3.frac (189205555886211610199609375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9466252449720499844617379028851 : Int) * 543289955777803895972036608 + (189205555886211610199609375 : Int) * 10865799115556077919440732160000) * (10865799115556077919440732160000 : Int) = (-5682141331996267640625191528851 : Int) * 10865799115556077919440732160000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.hi)) = N3.frac (-5682141331996267640625191528851) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1358224889444509739930091520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-574976621487 : Int) * 1358224889444509739930091520000 ≤ (-710267666501999206909430112543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84042478820512489643685445632 rfl
  have hInt80 : (-710267666501999206909430112543 : Int) * 1099511627776 < ((-574976621487 : Int)+1) * 1358224889444509739930091520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274182410623997250286406074367 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.lo))) = N3.frac (-574976621487) 1099511627776 := root129_rdn_cert (-574976621487 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10865799115556077919440732160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-574976621484 : Int)-1) * 10865799115556077919440732160000 < (-5682141331996267640625191528851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629724077080853852857380634623 rfl
  have hInt84 : (-5682141331996267640625191528851 : Int) * 1099511627776 ≤ (-574976621484 : Int) * 10865799115556077919440732160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10236075038475224066583351525376 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.hi))) = N3.frac (-574976621484) 1099511627776 := root129_rup_cert (-574976621484 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P05.g.lo = N3.frac (-574976621487) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-574976621487 : Int) * 1099511627776 = (-574976621487 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.lo))) = q11EdgeS003G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P05.g.hi = N3.frac (-143744155371) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-574976621484 : Int) * 274877906944 = (-143744155371 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P05AtanValue.hi))) = q11EdgeS003G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P05.l.lo = N3.frac (57678136121) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (57678136121 : Int) * 137438953472 = (57678136121 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.lo) = q11EdgeS003G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P05.l.hi = N3.frac (461425088969) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (461425088969 : Int) * 1099511627776 = (461425088969 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P05LogValue.hi) = q11EdgeS003G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P05.a.lo = N3.frac (1547490969363) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1547490969363 : Int) * 1099511627776 = (1547490969363 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082P05AtanValue.lo = q11EdgeS003G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P05.a.hi = N3.frac (1547490969365) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1547490969365 : Int) * 1099511627776 = (1547490969365 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082P05AtanValue.hi = q11EdgeS003G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P05_exact : edge (q11EdgeS003G011082X - pinnedEdge 5) q11EdgeS003G011082Y = q11EdgeS003G011082P05 := by
  rw [q11EdgeS003G011082P05U_exact]
  exact q11EdgeS003G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
