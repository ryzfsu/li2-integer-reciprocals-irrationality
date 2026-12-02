/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G021.Coordinates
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
def q11EdgeS003G021082P06U : Rat := ((6918464007881632476921 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082P06LogArgument : Rat := ((50453364086934398102960169189255857597640241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082P06AtanArgument : Rat := ((6918464007881632476921 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082P06U_exact : q11EdgeS003G021082X - pinnedEdge 6 = q11EdgeS003G021082P06U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (32 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (6918464007881632476921 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 6) = N3.frac (6918464007881632476921) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P06U = N3.frac (6918464007881632476921) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6918464007881632476921 : Int) * 5098709782749406645000 = (6918464007881632476921 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 6) = q11EdgeS003G021082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P06LogArgument_exact : q11EdgeS003G021082P06U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P06LogArgument := by
  have hBridge1 : q11EdgeS003G021082P06U = N3.frac (6918464007881632476921) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6918464007881632476921 : Int) * (6918464007881632476921 : Int) * (25996841448704501507676213099570156025000000 : Int) = (47865144228353581167737669189255857597640241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082P06U * q11EdgeS003G021082P06U) = N3.frac (47865144228353581167737669189255857597640241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06U ^ 2) = (q11EdgeS003G021082P06U * q11EdgeS003G021082P06U) := pow_two q11EdgeS003G021082P06U
  have hBridge8 : (q11EdgeS003G021082P06U ^ 2) = N3.frac (47865144228353581167737669189255857597640241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321758907170000000 : Int) * (321758907170000000 : Int) * (1039873657948180060307048523982806241 : Int) = (103528794343232677408900000000000000 : Int) * 1019741956549881329 * 1019741956549881329 := rfl
  have hBridge14 : (q11EdgeS003G021082Y * q11EdgeS003G021082Y) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G021082Y ^ 2) = (q11EdgeS003G021082Y * q11EdgeS003G021082Y) := pow_two q11EdgeS003G021082Y
  have hBridge16 : (q11EdgeS003G021082Y ^ 2) = N3.frac (103528794343232677408900000000000000) (1039873657948180060307048523982806241) := hBridge15.trans hBridge14
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1039873657948180060307048523982806241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((47865144228353581167737669189255857597640241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P06U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P06LogArgument = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 = (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P06U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P06AtanArgument_exact : q11EdgeS003G021082P06U / q11EdgeS003G021082Y = q11EdgeS003G021082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P06U = N3.frac (6918464007881632476921) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6918464007881632476921 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (6918464007881632476921 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P06U / q11EdgeS003G021082Y) = N3.frac (6918464007881632476921) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P06AtanArgument = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6918464007881632476921 : Int) * 1608794535850000000000 = (6918464007881632476921 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P06U / q11EdgeS003G021082Y) = q11EdgeS003G021082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P06LogK : Int := 1
def q11EdgeS003G021082P06LogDown : Rat := ((133367308735 : Rat) / 137438953472)
def q11EdgeS003G021082P06LogUp : Rat := ((1066938469881 : Rat) / 1099511627776)
def q11EdgeS003G021082P06LogY : Rat := ((-4071644737 : Rat) / 270806262207)
theorem q11EdgeS003G021082P06LogK_exact : logRed q11EdgeS003G021082P06LogArgument = q11EdgeS003G021082P06LogK := by
  have hBridge1 : q11EdgeS003G021082P06LogArgument = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-986133167276106896081024326322277329846639 : Int) * 50453364086934398102960169189255857597640241 + (1913837718514938165932026439518544838320673 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P06LogArgument.num = (50453364086934398102960169189255857597640241 : Int) ∧ q11EdgeS003G021082P06LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (-986133167276106896081024326322277329846639) (1913837718514938165932026439518544838320673) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50453364086934398102960169189255857597640241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50453364086934398102960169189255857597640241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50453364086934398102960169189255857597640241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25996841448704501507676213099570156025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25996841448704501507676213099570156025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25996841448704501507676213099570156025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51993682897409003015352426199140312050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50453364086934398102960169189255857597640241 : Int) * 1 * (51993682897409003015352426199140312050000000 : Int) = (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P06LogArgument / pow2z (1 : Int)) = N3.frac (50453364086934398102960169189255857597640241) (51993682897409003015352426199140312050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51993682897409003015352426199140312050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51993682897409003015352426199140312049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50453364086934398102960169189255857597640241 : Int) * 3 ≤ (4 : Int) * 51993682897409003015352426199140312050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56614639328832817752529197228793675407079277 rfl
  have hBridge42 : (q11EdgeS003G021082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51993682897409003015352426199140312050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51993682897409003015352426199140312049999999 rfl
  have hInt45 : (2 : Int) * 51993682897409003015352426199140312050000000 ≤ (50453364086934398102960169189255857597640241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47372726465985188278175655169486948692920723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G021082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50453364086934398102960169189255857597640241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G021082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G021082P06LogDown_exact : rdn (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK) = q11EdgeS003G021082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogArgument = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51993682897409003015352426199140312050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50453364086934398102960169189255857597640241 : Int) * 1 * (51993682897409003015352426199140312050000000 : Int) = (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK) = N3.frac (50453364086934398102960169189255857597640241) (51993682897409003015352426199140312050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51993682897409003015352426199140312050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1066938469880 : Int) * 51993682897409003015352426199140312050000000 ≤ (50453364086934398102960169189255857597640241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12933338176118311514681487271552184350934016 rfl
  have hInt18 : (50453364086934398102960169189255857597640241 : Int) * 1099511627776 < ((1066938469880 : Int)+1) * 51993682897409003015352426199140312050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39060344721290691500670938927588127699065983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK)) = N3.frac (1066938469880) 1099511627776 := root129_rdn_cert (1066938469880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P06LogDown = N3.frac (133367308735) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066938469880 : Int) * 137438953472 = (133367308735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK)) = q11EdgeS003G021082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P06LogUp_exact : rup (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK) = q11EdgeS003G021082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G021082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogArgument = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51993682897409003015352426199140312050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50453364086934398102960169189255857597640241 : Int) * 1 * (51993682897409003015352426199140312050000000 : Int) = (50453364086934398102960169189255857597640241 : Int) * 25996841448704501507676213099570156025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK) = N3.frac (50453364086934398102960169189255857597640241) (51993682897409003015352426199140312050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51993682897409003015352426199140312050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1066938469881 : Int)-1) * 51993682897409003015352426199140312050000000 < (50453364086934398102960169189255857597640241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12933338176118311514681487271552184350934015 rfl
  have hInt18 : (50453364086934398102960169189255857597640241 : Int) * 1099511627776 ≤ (1066938469881 : Int) * 51993682897409003015352426199140312050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39060344721290691500670938927588127699065984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK)) = N3.frac (1066938469881) 1099511627776 := root129_rup_cert (1066938469881 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P06LogUp = N3.frac (1066938469881) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066938469881 : Int) * 1099511627776 = (1066938469881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P06LogArgument / pow2z q11EdgeS003G021082P06LogK)) = q11EdgeS003G021082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P06LogY_exact : logCoordinate q11EdgeS003G021082P06LogDown = q11EdgeS003G021082P06LogY := by
  have hBridge1 : q11EdgeS003G021082P06LogDown = N3.frac (133367308735) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((133367308735 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-4071644737 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P06LogDown - (1 : Rat)) = N3.frac (-4071644737) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((133367308735 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (270806262207 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P06LogDown + (1 : Rat)) = N3.frac (270806262207) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4071644737 : Int) * 137438953472 * (270806262207 : Int) = (-4071644737 : Int) * 137438953472 * (270806262207 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P06LogDown - (1 : Rat)) / (q11EdgeS003G021082P06LogDown + (1 : Rat))) = N3.frac (-4071644737) (270806262207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P06LogDown = ((q11EdgeS003G021082P06LogDown - (1 : Rat)) / (q11EdgeS003G021082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P06LogDown = N3.frac (-4071644737) (270806262207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt23 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4071644737 : Int) * 270806262207 = (-4071644737 : Int) * 270806262207 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P06LogDown = q11EdgeS003G021082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P06LogH0 : Rat := ((272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756 : Rat) / 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955)
def q11EdgeS003G021082P06LogH1 : Rat := ((1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129 : Rat) / 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795)
def q11EdgeS003G021082P06LogH2 : Rat := ((10124925128208469711219648179773755272902288459966475355771098899610656 : Rat) / 50616451118939714076282199084671440255040995153858253552601160171222955)
def q11EdgeS003G021082P06LogH3 : Rat := ((19723437523268513511191252847503201998364658877 : Rat) / 138039787481673391461402455203635808311897320559)
def q11EdgeS003G021082P06LogH4 : Rat := ((29883168621243328141180 : Rat) / 268898782718596933873113)
def q11EdgeS003G021082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P06LogP1 : Rat := ((16578290864339799169 : Rat) / 73336031650526436510849)
def q11EdgeS003G021082P06LogP2 : Rat := ((274839727982652445414170447507253090561 : Rat) / 5378173538247015251742952800141654869294700801)
def q11EdgeS003G021082P06LogP3 : Rat := ((4556372951572442497473691973415838463870513656349309543809 : Rat) / 394413904822906862932069083776660573415903858341752625085203845490049)
def q11EdgeS003G021082P06LogP4 : Rat := ((75536876077578389632631843927171770810413002629504431066867399417686067294721 : Rat) / 28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601)
def q11EdgeS003G021082P06LogP5 : Rat := ((1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849 : Rat) / 2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249)
def q11EdgeS003G021082P06LogP6 : Rat := ((20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481 : Rat) / 155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401)
theorem q11EdgeS003G021082P06LogH6_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 6 0 = q11EdgeS003G021082P06LogH6 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P06LogH5_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 5 1 = q11EdgeS003G021082P06LogH5 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 73336031650526436510849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH6)) = q11EdgeS003G021082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 5 0 q11EdgeS003G021082P06LogH6 q11EdgeS003G021082P06LogH5 q11EdgeS003G021082P06LogH6_exact hBridge32
theorem q11EdgeS003G021082P06LogH4_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 4 2 = q11EdgeS003G021082P06LogH4 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH4 = N3.frac (29883168621243328141180) (268898782718596933873113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (806696348155790801619339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (1 : Int) * (806696348155790801619339 : Int) = (16578290864339799169 : Int) * 73336031650526436510849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH5) = N3.frac (16578290864339799169) (806696348155790801619339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (806696348155790801619339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268898782718596933873113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 806696348155790801619339 + (16578290864339799169 : Int) * 9) * (268898782718596933873113 : Int) = (29883168621243328141180 : Int) * 9 * 806696348155790801619339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH5)) = N3.frac (29883168621243328141180) (268898782718596933873113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268898782718596933873113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268898782718596933873113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29883168621243328141180 : Int) * 268898782718596933873113 = (29883168621243328141180 : Int) * 268898782718596933873113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH5)) = q11EdgeS003G021082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 4 1 q11EdgeS003G021082P06LogH5 q11EdgeS003G021082P06LogH4 q11EdgeS003G021082P06LogH5_exact hBridge32
theorem q11EdgeS003G021082P06LogH3_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 3 3 = q11EdgeS003G021082P06LogH3 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH3 = N3.frac (19723437523268513511191252847503201998364658877) (138039787481673391461402455203635808311897320559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH4 = N3.frac (29883168621243328141180) (268898782718596933873113) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (268898782718596933873113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19719969640239055923057493600519401187413902937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (29883168621243328141180 : Int) * (19719969640239055923057493600519401187413902937 : Int) = (495411861351084019108463854828687278679420 : Int) * 73336031650526436510849 * 268898782718596933873113 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH4) = N3.frac (495411861351084019108463854828687278679420) (19719969640239055923057493600519401187413902937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19719969640239055923057493600519401187413902937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138039787481673391461402455203635808311897320559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19719969640239055923057493600519401187413902937 + (495411861351084019108463854828687278679420 : Int) * 7) * (138039787481673391461402455203635808311897320559 : Int) = (19723437523268513511191252847503201998364658877 : Int) * 7 * 19719969640239055923057493600519401187413902937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH4)) = N3.frac (19723437523268513511191252847503201998364658877) (138039787481673391461402455203635808311897320559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138039787481673391461402455203635808311897320559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138039787481673391461402455203635808311897320559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19723437523268513511191252847503201998364658877 : Int) * 138039787481673391461402455203635808311897320559 = (19723437523268513511191252847503201998364658877 : Int) * 138039787481673391461402455203635808311897320559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH4)) = q11EdgeS003G021082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 3 2 q11EdgeS003G021082P06LogH4 q11EdgeS003G021082P06LogH3 q11EdgeS003G021082P06LogH4_exact hBridge32
theorem q11EdgeS003G021082P06LogH2_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 2 4 = q11EdgeS003G021082P06LogH2 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH2 = N3.frac (10124925128208469711219648179773755272902288459966475355771098899610656) (50616451118939714076282199084671440255040995153858253552601160171222955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH3 = N3.frac (19723437523268513511191252847503201998364658877) (138039787481673391461402455203635808311897320559) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138039787481673391461402455203635808311897320559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10123290223787942815256439816934288051008199030771650710520232034244591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (19723437523268513511191252847503201998364658877 : Int) * (10123290223787942815256439816934288051008199030771650710520232034244591 : Int) = (326980884105379192641672567893444378817885838964929050173373073213 : Int) * 73336031650526436510849 * 138039787481673391461402455203635808311897320559 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH3) = N3.frac (326980884105379192641672567893444378817885838964929050173373073213) (10123290223787942815256439816934288051008199030771650710520232034244591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10123290223787942815256439816934288051008199030771650710520232034244591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50616451118939714076282199084671440255040995153858253552601160171222955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10123290223787942815256439816934288051008199030771650710520232034244591 + (326980884105379192641672567893444378817885838964929050173373073213 : Int) * 5) * (50616451118939714076282199084671440255040995153858253552601160171222955 : Int) = (10124925128208469711219648179773755272902288459966475355771098899610656 : Int) * 5 * 10123290223787942815256439816934288051008199030771650710520232034244591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH3)) = N3.frac (10124925128208469711219648179773755272902288459966475355771098899610656) (50616451118939714076282199084671440255040995153858253552601160171222955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50616451118939714076282199084671440255040995153858253552601160171222955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50616451118939714076282199084671440255040995153858253552601160171222955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10124925128208469711219648179773755272902288459966475355771098899610656 : Int) * 50616451118939714076282199084671440255040995153858253552601160171222955 = (10124925128208469711219648179773755272902288459966475355771098899610656 : Int) * 50616451118939714076282199084671440255040995153858253552601160171222955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH3)) = q11EdgeS003G021082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 2 3 q11EdgeS003G021082P06LogH3 q11EdgeS003G021082P06LogH2 q11EdgeS003G021082P06LogH3_exact hBridge32
theorem q11EdgeS003G021082P06LogH1_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 1 5 = q11EdgeS003G021082P06LogH1 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH1 = N3.frac (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129) (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH2 = N3.frac (10124925128208469711219648179773755272902288459966475355771098899610656) (50616451118939714076282199084671440255040995153858253552601160171222955) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50616451118939714076282199084671440255040995153858253552601160171222955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (10124925128208469711219648179773755272902288459966475355771098899610656 : Int) * (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) = (167853953755102943245685868182671583055687320190296413973756056656405790282151299332344864 : Int) * 73336031650526436510849 * 50616451118939714076282199084671440255040995153858253552601160171222955 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH2) = N3.frac (167853953755102943245685868182671583055687320190296413973756056656405790282151299332344864) (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 + (167853953755102943245685868182671583055687320190296413973756056656405790282151299332344864 : Int) * 3) * (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) = (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129 : Int) * 3 * 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH2)) = N3.frac (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129) (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129 : Int) * 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 = (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129 : Int) * 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH2)) = q11EdgeS003G021082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 1 4 q11EdgeS003G021082P06LogH2 q11EdgeS003G021082P06LogH1 q11EdgeS003G021082P06LogH2_exact hBridge32
theorem q11EdgeS003G021082P06LogH0_exact : hsum (q11EdgeS003G021082P06LogY ^ 2) 0 6 = q11EdgeS003G021082P06LogH0 := by
  have hBridge1 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt2 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge6 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge8 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P06LogH0 = N3.frac (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756) (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P06LogH1 = N3.frac (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129) (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795) := rfl
  have hInt19 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16578290864339799169 : Int) * (1237504407719050814229510836329436493018653589712946578520486249078015792635340067915150791129 : Int) * (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) = (20515708017068974161669631349253257463940582118484959436489562015850352115206813513957248762866244746791326771801 : Int) * 73336031650526436510849 * 3712009661295887133858795451383761464306793707178268846319537479064078160535173749847455338795 := rfl
  have hBridge23 : ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH1) = N3.frac (20515708017068974161669631349253257463940582118484959436489562015850352115206813513957248762866244746791326771801) (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 + (20515708017068974161669631349253257463940582118484959436489562015850352115206813513957248762866244746791326771801 : Int) * 1) * (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) = (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756 : Int) * 1 * 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH1)) = N3.frac (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756) (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756 : Int) * 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 = (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756 : Int) * 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P06LogY ^ 2) * q11EdgeS003G021082P06LogH1)) = q11EdgeS003G021082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 0 5 q11EdgeS003G021082P06LogH1 q11EdgeS003G021082P06LogH0 q11EdgeS003G021082P06LogH1_exact hBridge32
theorem q11EdgeS003G021082P06LogP0_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P06LogP0 := by
  have hBridge1 : q11EdgeS003G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P06LogP1_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P06LogP1 := by
  have hBridge1 : q11EdgeS003G021082P06LogP1 = N3.frac (16578290864339799169) (73336031650526436510849) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16578290864339799169 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 1 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP0 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16578290864339799169 : Int) * 73336031650526436510849 = (16578290864339799169 : Int) * 73336031650526436510849 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP0 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 0 q11EdgeS003G021082P06LogP0 q11EdgeS003G021082P06LogP1 q11EdgeS003G021082P06LogP0_exact hBridge19
theorem q11EdgeS003G021082P06LogP2_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P06LogP2 := by
  have hBridge1 : q11EdgeS003G021082P06LogP2 = N3.frac (274839727982652445414170447507253090561) (5378173538247015251742952800141654869294700801) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP1 = N3.frac (16578290864339799169) (73336031650526436510849) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5378173538247015251742952800141654869294700801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16578290864339799169 : Int) * (16578290864339799169 : Int) * (5378173538247015251742952800141654869294700801 : Int) = (274839727982652445414170447507253090561 : Int) * 73336031650526436510849 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP1 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (274839727982652445414170447507253090561) (5378173538247015251742952800141654869294700801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5378173538247015251742952800141654869294700801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5378173538247015251742952800141654869294700801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274839727982652445414170447507253090561 : Int) * 5378173538247015251742952800141654869294700801 = (274839727982652445414170447507253090561 : Int) * 5378173538247015251742952800141654869294700801 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP1 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 1 q11EdgeS003G021082P06LogP1 q11EdgeS003G021082P06LogP2 q11EdgeS003G021082P06LogP1_exact hBridge19
theorem q11EdgeS003G021082P06LogP3_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P06LogP3 := by
  have hBridge1 : q11EdgeS003G021082P06LogP3 = N3.frac (4556372951572442497473691973415838463870513656349309543809) (394413904822906862932069083776660573415903858341752625085203845490049) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP2 = N3.frac (274839727982652445414170447507253090561) (5378173538247015251742952800141654869294700801) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (5378173538247015251742952800141654869294700801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394413904822906862932069083776660573415903858341752625085203845490049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274839727982652445414170447507253090561 : Int) * (16578290864339799169 : Int) * (394413904822906862932069083776660573415903858341752625085203845490049 : Int) = (4556372951572442497473691973415838463870513656349309543809 : Int) * 5378173538247015251742952800141654869294700801 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP2 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (4556372951572442497473691973415838463870513656349309543809) (394413904822906862932069083776660573415903858341752625085203845490049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (394413904822906862932069083776660573415903858341752625085203845490049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (394413904822906862932069083776660573415903858341752625085203845490049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4556372951572442497473691973415838463870513656349309543809 : Int) * 394413904822906862932069083776660573415903858341752625085203845490049 = (4556372951572442497473691973415838463870513656349309543809 : Int) * 394413904822906862932069083776660573415903858341752625085203845490049 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP2 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 2 q11EdgeS003G021082P06LogP2 q11EdgeS003G021082P06LogP3 q11EdgeS003G021082P06LogP2_exact hBridge19
theorem q11EdgeS003G021082P06LogP4_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P06LogP4 := by
  have hBridge1 : q11EdgeS003G021082P06LogP4 = N3.frac (75536876077578389632631843927171770810413002629504431066867399417686067294721) (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP3 = N3.frac (4556372951572442497473691973415838463870513656349309543809) (394413904822906862932069083776660573415903858341752625085203845490049) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (394413904822906862932069083776660573415903858341752625085203845490049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4556372951572442497473691973415838463870513656349309543809 : Int) * (16578290864339799169 : Int) * (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 : Int) = (75536876077578389632631843927171770810413002629504431066867399417686067294721 : Int) * 394413904822906862932069083776660573415903858341752625085203845490049 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP3 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (75536876077578389632631843927171770810413002629504431066867399417686067294721) (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75536876077578389632631843927171770810413002629504431066867399417686067294721 : Int) * 28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 = (75536876077578389632631843927171770810413002629504431066867399417686067294721 : Int) * 28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP3 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 3 q11EdgeS003G021082P06LogP3 q11EdgeS003G021082P06LogP4 q11EdgeS003G021082P06LogP3_exact hBridge19
theorem q11EdgeS003G021082P06LogP5_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P06LogP5 := by
  have hBridge1 : q11EdgeS003G021082P06LogP5 = N3.frac (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849) (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP4 = N3.frac (75536876077578389632631843927171770810413002629504431066867399417686067294721) (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75536876077578389632631843927171770810413002629504431066867399417686067294721 : Int) * (16578290864339799169 : Int) * (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 : Int) = (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849 : Int) * 28924750607500419224873730790003336085507483432557939062230162174525284367806548700110041601 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP4 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849) (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849 : Int) * 2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 = (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849 : Int) * 2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP4 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 4 q11EdgeS003G021082P06LogP4 q11EdgeS003G021082P06LogP5 q11EdgeS003G021082P06LogP4_exact hBridge19
theorem q11EdgeS003G021082P06LogP6_exact : (q11EdgeS003G021082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P06LogP6 := by
  have hBridge1 : q11EdgeS003G021082P06LogP6 = N3.frac (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481) (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401) := rfl
  have hBridge2 : q11EdgeS003G021082P06LogP5 = N3.frac (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849) (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249) := rfl
  have hBridge3 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hInt4 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge8 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge10 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge9.trans hBridge8
  have hInt11 : (2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1252272302597685339810509930782832165234362421801158081243666001424003175207483159298568273886849 : Int) * (16578290864339799169 : Int) * (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 : Int) = (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481 : Int) * 2121226426035234516450598402255311446722050607899844113020196968062573887778435805844053971614851398412778677829249 * 73336031650526436510849 := rfl
  have hBridge15 : (q11EdgeS003G021082P06LogP5 * (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481) (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481 : Int) * 155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 = (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481 : Int) * 155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 := rfl
  have hBridge19 : (q11EdgeS003G021082P06LogP5 * (q11EdgeS003G021082P06LogY ^ 2)) = q11EdgeS003G021082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06LogY ^ 2) 5 q11EdgeS003G021082P06LogP5 q11EdgeS003G021082P06LogP6 q11EdgeS003G021082P06LogP5_exact hBridge19
def q11EdgeS003G021082P06LogPositive : QI := ⟨((91132248625 : Rat) / 137438953472), ((364528994501 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P06LogPositive_exact : logPos q11EdgeS003G021082P06LogArgument q11EdgeS003G021082P06LogK = q11EdgeS003G021082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P06LogArgument q11EdgeS003G021082P06LogK q11EdgeS003G021082P06LogDown q11EdgeS003G021082P06LogUp q11EdgeS003G021082P06LogY q11EdgeS003G021082P06LogH0 q11EdgeS003G021082P06LogP6 q11EdgeS003G021082P06LogPositive
    q11EdgeS003G021082P06LogDown_exact q11EdgeS003G021082P06LogUp_exact q11EdgeS003G021082P06LogY_exact q11EdgeS003G021082P06LogH0_exact q11EdgeS003G021082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06LogDown = N3.frac (133367308735) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G021082P06LogUp = N3.frac (1066938469881) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082P06LogY = N3.frac (-4071644737) (270806262207) := rfl
  have hBridge7 : q11EdgeS003G021082P06LogH0 = N3.frac (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756) (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955) := rfl
  have hBridge8 : q11EdgeS003G021082P06LogP6 = N3.frac (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481) (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (133367308735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133367308734 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (270806262207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270806262206 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4071644737 : Int) * 1 < (0 : Int) * 270806262207 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4071644736 rfl
  have hBridge16 : q11EdgeS003G021082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082P06LogY) = N3.frac (4071644737) (270806262207) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4071644737) (270806262207))
  have hInt18 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4071644737 : Int) * (272244573715872165251988464587447555586793768595931812797028433796712832617014468563500883606002129041053388314858756 : Int) * (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) = (-1108483185747039435013053110622191715968483794608021645185890071707738732825428897579430323029228150320799885468211952765767172 : Int) * 270806262207 * 272224058007855096277826794956098302329329828013813327837591944234696982264899261749986926357239262796306596988086955 := rfl
  have hBridge22 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0) = N3.frac (-1108483185747039435013053110622191715968483794608021645185890071707738732825428897579430323029228150320799885468211952765767172) (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1108483185747039435013053110622191715968483794608021645185890071707738732825428897579430323029228150320799885468211952765767172 : Int) * (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) = (-2216966371494078870026106221244383431936967589216043290371780143415477465650857795158860646058456300641599770936423905531534344 : Int) * 1 * 73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) = N3.frac (-2216966371494078870026106221244383431936967589216043290371780143415477465650857795158860646058456300641599770936423905531534344) (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42127252671921768590941687363314836813907418172694577282137340187179856521440786129657918611168327968738146164595868670035043046646906923937385699007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4071644737 : Int) * (20760534473820971424311722296469392744896422845424160484074498828519195023646638459822175243369746668804051690228481 : Int) * (42127252671921768590941687363314836813907418172694577282137340187179856521440786129657918611168327968738146164595868670035043046646906923937385699007 : Int) = (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 270806262207 * 155562328317653033552036213320810656352177012464334874582848535269580323517916506529857133656266417140276460137981009543542143316958022401 := rfl
  have hBridge32 : ((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) = N3.frac (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497) (42127252671921768590941687363314836813907418172694577282137340187179856521440786129657918611168327968738146164595868670035043046646906923937385699007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (270806262207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4071644737 : Int) * (-4071644737 : Int) * (73336031650526436510849 : Int) = (16578290864339799169 : Int) * 270806262207 * 270806262207 := rfl
  have hBridge37 : (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) = N3.frac (16578290864339799169) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082P06LogY ^ 2) = (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogY) := pow_two q11EdgeS003G021082P06LogY
  have hBridge39 : (q11EdgeS003G021082P06LogY ^ 2) = N3.frac (16578290864339799169) (73336031650526436510849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 73336031650526436510849 - (16578290864339799169 : Int) * 1) * (73336031650526436510849 : Int) = (73319453359662096711680 : Int) * 1 * 73336031650526436510849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2)) = N3.frac (73319453359662096711680) (73336031650526436510849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42127252671921768590941687363314836813907418172694577282137340187179856521440786129657918611168327968738146164595868670035043046646906923937385699007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73336031650526436510849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (42117729415312537517814446240081925940821296895355517792855203893616326503657157490877705553096040726110173550425904266057103579819889050563893002240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73319453359662096711680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 73336031650526436510849 * (42117729415312537517814446240081925940821296895355517792855203893616326503657157490877705553096040726110173550425904266057103579819889050563893002240 : Int) = (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 42127252671921768590941687363314836813907418172694577282137340187179856521440786129657918611168327968738146164595868670035043046646906923937385699007 * (73319453359662096711680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))) = N3.frac (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497) (42117729415312537517814446240081925940821296895355517792855203893616326503657157490877705553096040726110173550425904266057103579819889050563893002240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42117729415312537517814446240081925940821296895355517792855203893616326503657157490877705553096040726110173550425904266057103579819889050563893002240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * (21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 : Int) = (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 1 * 42117729415312537517814446240081925940821296895355517792855203893616326503657157490877705553096040726110173550425904266057103579819889050563893002240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2)))) = N3.frac (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497) (21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G021082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G021082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1066938469881 : Int) * 137438953472 - (133367308735 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1066938469880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (133367308735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1066938469880 : Int) = (1 : Int) * 1099511627776 * (133367308735 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) / q11EdgeS003G021082P06LogDown) = N3.frac (1) (1066938469880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2216966371494078870026106221244383431936967589216043290371780143415477465650857795158860646058456300641599770936423905531534344 : Int) * 21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 - (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685) * (324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248 : Int) = (-9752805748481965740002375101182815320835040984558705511619789127153352789200155377175228147711765449125030448886897413802219629655229439996906935529 : Int) * 73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 * 21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) = N3.frac (-9752805748481965740002375101182815320835040984558705511619789127153352789200155377175228147711765449125030448886897413802219629655229439996906935529) (324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9752805748481965740002375101182815320835040984558705511619789127153352789200155377175228147711765449125030448886897413802219629655229439996906935529 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248) * (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Int) = (102538748645429296645913313623888315104778378202158052563288151289872832093740881895120229960496105260140531448015392210001054849389720905240177668901964729661300483 : Int) * 324306516497906538887171236048630829744323986094237487004985069980845714078160112679758332758839513591048336338279462848639697564613145689341976117248 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogK : Rat) * L2.lo)) = N3.frac (102538748645429296645913313623888315104778378202158052563288151289872832093740881895120229960496105260140531448015392210001054849389720905240177668901964729661300483) (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2216966371494078870026106221244383431936967589216043290371780143415477465650857795158860646058456300641599770936423905531534344 : Int) * 21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 + (84529520927640222580026217935825156651343503688697847567625305471052845921507426032676745785558123169059299148794748991154497 : Int) * 73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685) * (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) = (-48764028742409828699998857959691220009897880885231410483974638736198704477475362588833598600286915102016120025583511118043063016207232808639896885107 : Int) * 73719979631928785268274392755011581914264052271694946076338176361892272926419938209907685257920535153451984335119752391046209685 * 21058864707656268758907223120040962970410648447677758896427601946808163251828578745438852776548020363055086775212952133028551789909944525281946501120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) = N3.frac (-48764028742409828699998857959691220009897880885231410483974638736198704477475362588833598600286915102016120025583511118043063016207232808639896885107) (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1066938469880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48764028742409828699998857959691220009897880885231410483974638736198704477475362588833598600286915102016120025583511118043063016207232808639896885107 : Int) * 1066938469880 + (1 : Int) * 1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240) * (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) = (-48764028740890029172410440759075643514360117280001062417980890096744195740304446238942015325212222503479335913019216969759973540544058694295096268659 : Int) * 1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 * 1066938469880 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) / q11EdgeS003G021082P06LogDown)) = N3.frac (-48764028740890029172410440759075643514360117280001062417980890096744195740304446238942015325212222503479335913019216969759973540544058694295096268659) (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48764028740890029172410440759075643514360117280001062417980890096744195740304446238942015325212222503479335913019216969759973540544058694295096268659 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240) * (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Int) = (102538748645574236023623939017691717603429019054422039082991031717185087537382664273969102525168327903567866042285093945231154173561119623114002446200802937711714557 : Int) * 1621532582489532694435856180243154148721619930471187435024925349904228570390800563398791663794197567955241681691397314243198487823065728446709880586240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) / q11EdgeS003G021082P06LogDown)) + ((q11EdgeS003G021082P06LogK : Rat) * L2.hi)) = N3.frac (102538748645574236023623939017691717603429019054422039082991031717185087537382664273969102525168327903567866042285093945231154173561119623114002446200802937711714557) (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (729057989000 : Int) * 154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 ≤ (102538748645429296645913313623888315104778378202158052563288151289872832093740881895120229960496105260140531448015392210001054849389720905240177668901964729661300483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11544206100195181013960114502063783090960108763825793218962059592088543216498326236450285340556582458833879423720661759814091448015952513908414474436283216385015808 rfl
  have hInt115 : (102538748645429296645913313623888315104778378202158052563288151289872832093740881895120229960496105260140531448015392210001054849389720905240177668901964729661300483 : Int) * 1099511627776 < ((729057989000 : Int)+1) * 154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143097191613421447102252366066169148877883344688397739936948942557896633860871417434851715067062661921663259714634337233410861995803639813849409525563716783614984191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogK : Rat) * L2.lo))) = N3.frac (729057989000) 1099511627776 := root129_rdn_cert (729057989000 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((729057989002 : Int)-1) * 154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 < (102538748645574236023623939017691717603429019054422039082991031717185087537382664273969102525168327903567866042285093945231154173561119623114002446200802937711714557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16265339502028771929487738952502618140456408453037414573039488914596538953205969250291635499611625396813017146223936596441244716364826856996881001610009190944735231 rfl
  have hInt119 : (102538748645574236023623939017691717603429019054422039082991031717185087537382664273969102525168327903567866042285093945231154173561119623114002446200802937711714557 : Int) * 1099511627776 ≤ (729057989002 : Int) * 154641397713616628116212480568232931968843453452223533155911002149985177077369743671302000407619244380497139138354998993224953443819592327757824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138376058211587856186724741615730313828387044999186118582871513235388638124163774421010364908007618983684121992131062396783708727454765470760942998389990809055264768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) / q11EdgeS003G021082P06LogDown)) + ((q11EdgeS003G021082P06LogK : Rat) * L2.hi))) = N3.frac (729057989002) 1099511627776 := root129_rup_cert (729057989002 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082P06LogPositive.lo = N3.frac (91132248625) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G021082P06LogPositive.hi = N3.frac (364528994501) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (729057989000 : Int) * 137438953472 = (91132248625 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogK : Rat) * L2.lo))) = q11EdgeS003G021082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (729057989002 : Int) * 549755813888 = (364528994501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082P06LogY * q11EdgeS003G021082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P06LogY) * q11EdgeS003G021082P06LogP6) / ((1 : Rat) - (q11EdgeS003G021082P06LogY ^ 2))))) + ((q11EdgeS003G021082P06LogUp - q11EdgeS003G021082P06LogDown) / q11EdgeS003G021082P06LogDown)) + ((q11EdgeS003G021082P06LogK : Rat) * L2.hi))) = q11EdgeS003G021082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082P06LogValue : QI := ⟨((91132248625 : Rat) / 137438953472), ((364528994501 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P06LogValue_exact : logI q11EdgeS003G021082P06LogArgument = q11EdgeS003G021082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P06LogArgument q11EdgeS003G021082P06LogK q11EdgeS003G021082P06LogPositive q11EdgeS003G021082P06LogValue q11EdgeS003G021082P06LogK_exact q11EdgeS003G021082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06LogArgument = N3.frac (50453364086934398102960169189255857597640241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (50453364086934398102960169189255857597640241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50453364086934398102960169189255857597640240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P06LogPositive.lo = N3.frac (91132248625) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G021082P06LogPositive.hi = N3.frac (364528994501) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082P06LogValue.lo = N3.frac (91132248625) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G021082P06LogValue.hi = N3.frac (364528994501) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (91132248625 : Int) * 137438953472 = (91132248625 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G021082P06LogPositive.lo = q11EdgeS003G021082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364528994501 : Int) * 549755813888 = (364528994501 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082P06LogPositive.hi = q11EdgeS003G021082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P06AtanMagnitude : Rat := ((6918464007881632476921 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082P06AtanReduced : Rat := ((1608794535850000000000 : Rat) / 6918464007881632476921)
def q11EdgeS003G021082P06AtanRatio : Rat := ((-483285864481632476921 : Rat) / 29282650567376529907684)
def q11EdgeS003G021082P06AtanDown : Rat := ((-4536631907 : Rat) / 274877906944)
def q11EdgeS003G021082P06AtanUp : Rat := ((-18146527627 : Rat) / 1099511627776)
def q11EdgeS003G021082P06AtanIndex : Nat := 1
theorem q11EdgeS003G021082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P06AtanArgument = q11EdgeS003G021082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P06AtanArgument = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (6918464007881632476921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6918464007881632476921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P06AtanMagnitude = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6918464007881632476921 : Int) * 1608794535850000000000 = (6918464007881632476921 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P06AtanArgument = q11EdgeS003G021082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P06AtanMagnitude = q11EdgeS003G021082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P06AtanMagnitude = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (6918464007881632476921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5309669472031632476920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (6918464007881632476921 : Int) = (1608794535850000000000 : Int) * 1 * (6918464007881632476921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P06AtanMagnitude) = N3.frac (1608794535850000000000) (6918464007881632476921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P06AtanReduced = N3.frac (1608794535850000000000) (6918464007881632476921) := rfl
  have hInt14 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 6918464007881632476921 = (1608794535850000000000 : Int) * 6918464007881632476921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P06AtanMagnitude) = q11EdgeS003G021082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P06AtanIndex_exact : atIdx q11EdgeS003G021082P06AtanReduced = q11EdgeS003G021082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P06AtanReduced = N3.frac (1608794535850000000000) (6918464007881632476921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6918464007881632476921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6918464007881632476920 rfl
  have hInt12 : (1 : Int) * 6918464007881632476921 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5951892278918367523079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6918464007881632476921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6918464007881632476920 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 6918464007881632476921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7885035736844897430762 rfl
  have hBridge25 : q11EdgeS003G021082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P06AtanIndex]
theorem q11EdgeS003G021082P06AtanRatio_exact : (q11EdgeS003G021082P06AtanReduced - (q11EdgeS003G021082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P06AtanReduced * ((q11EdgeS003G021082P06AtanIndex : Rat) / 4)) = q11EdgeS003G021082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P06AtanReduced = N3.frac (1608794535850000000000) (6918464007881632476921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27673856031526529907684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 6918464007881632476921) * (27673856031526529907684 : Int) = (-483285864481632476921 : Int) * 6918464007881632476921 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P06AtanReduced - ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-483285864481632476921) (27673856031526529907684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (6918464007881632476921 : Int) = (402198633962500000000 : Int) * 6918464007881632476921 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P06AtanReduced * ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (6918464007881632476921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6918464007881632476921 + (402198633962500000000 : Int) * 1) * (6918464007881632476921 : Int) = (7320662641844132476921 : Int) * 1 * 6918464007881632476921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P06AtanReduced * ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7320662641844132476921) (6918464007881632476921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27673856031526529907684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6918464007881632476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29282650567376529907684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7320662641844132476921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-483285864481632476921 : Int) * 6918464007881632476921 * (29282650567376529907684 : Int) = (-483285864481632476921 : Int) * 27673856031526529907684 * (7320662641844132476921 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P06AtanReduced - ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P06AtanReduced * ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-483285864481632476921) (29282650567376529907684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P06AtanRatio = N3.frac (-483285864481632476921) (29282650567376529907684) := rfl
  have hInt35 : (29282650567376529907684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29282650567376529907684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-483285864481632476921 : Int) * 29282650567376529907684 = (-483285864481632476921 : Int) * 29282650567376529907684 := rfl
  have hBridge38 : ((q11EdgeS003G021082P06AtanReduced - ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P06AtanReduced * ((q11EdgeS003G021082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P06AtanDown_exact : rdn q11EdgeS003G021082P06AtanRatio = q11EdgeS003G021082P06AtanDown := by
  have hBridge1 : q11EdgeS003G021082P06AtanRatio = N3.frac (-483285864481632476921) (29282650567376529907684) := rfl
  have hInt2 : 0 < (29282650567376529907684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18146527628 : Int) * 29282650567376529907684 ≤ (-483285864481632476921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4637008295360532935856 rfl
  have hInt4 : (-483285864481632476921 : Int) * 1099511627776 < ((-18146527628 : Int)+1) * 29282650567376529907684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24645642272015996971827 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P06AtanRatio) = N3.frac (-18146527628) 1099511627776 := root129_rdn_cert (-18146527628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18146527628 : Int) * 274877906944 = (-4536631907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P06AtanRatio) = q11EdgeS003G021082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P06AtanUp_exact : rup q11EdgeS003G021082P06AtanRatio = q11EdgeS003G021082P06AtanUp := by
  have hBridge1 : q11EdgeS003G021082P06AtanRatio = N3.frac (-483285864481632476921) (29282650567376529907684) := rfl
  have hInt2 : 0 < (29282650567376529907684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18146527627 : Int)-1) * 29282650567376529907684 < (-483285864481632476921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4637008295360532935855 rfl
  have hInt4 : (-483285864481632476921 : Int) * 1099511627776 ≤ (-18146527627 : Int) * 29282650567376529907684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24645642272015996971828 rfl
  have hBridge5 : (rup q11EdgeS003G021082P06AtanRatio) = N3.frac (-18146527627) 1099511627776 := root129_rup_cert (-18146527627 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P06AtanUp = N3.frac (-18146527627) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18146527627 : Int) * 1099511627776 = (-18146527627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P06AtanRatio) = q11EdgeS003G021082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P06AtanH0 : Rat := ((8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G021082P06AtanH1 : Rat := ((37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G021082P06AtanH2 : Rat := ((298873739996479126822698825733045801986578941906895602561762706510347453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G021082P06AtanH3 : Rat := ((565070373485666878536827574544395999810143427439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G021082P06AtanH4 : Rat := ((830951271723521063500655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G021082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P06AtanP1 : Rat := ((20581029059610456649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G021082P06AtanP2 : Rat := ((423578757152530077546030183902308309201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G021082P06AtanP3 : Rat := ((8717686709989902090025288917994981058160794945658698327449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G021082P06AtanP4 : Rat := ((179418963510882050327387575719840307372297941806725309159045512419167421258401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G021082P06AtanP5 : Rat := ((3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G021082P06AtanP6 : Rat := ((75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G021082P06AtanH6_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 6 0 = q11EdgeS003G021082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P06AtanH5_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 5 1 = q11EdgeS003G021082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20581029059610456649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH6)) = q11EdgeS003G021082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 5 0 q11EdgeS003G021082P06AtanH6 q11EdgeS003G021082P06AtanH5 q11EdgeS003G021082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a67b78efede6aaf4 : q11EdgeS003G021082P06AtanH4 = N3.frac (830951271723521063500655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanH4_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 4 2 = q11EdgeS003G021082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH4 = N3.frac (830951271723521063500655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a67b78efede6aaf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20581029059610456649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-20581029059610456649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH5) = N3.frac (-20581029059610456649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-20581029059610456649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830951271723521063500655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH5)) = N3.frac (830951271723521063500655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830951271723521063500655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830951271723521063500655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH5)) = q11EdgeS003G021082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 4 1 q11EdgeS003G021082P06AtanH5 q11EdgeS003G021082P06AtanH4 q11EdgeS003G021082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78f9250fdd4e5b70 : q11EdgeS003G021082P06AtanH3 = N3.frac (565070373485666878536827574544395999810143427439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanH3_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 3 3 = q11EdgeS003G021082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH3 = N3.frac (565070373485666878536827574544395999810143427439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78f9250fdd4e5b70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH4 = N3.frac (830951271723521063500655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a67b78efede6aaf4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-20581029059610456649 : Int) * (830951271723521063500655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-17101832270462051750524193943439171060605095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH4) = N3.frac (-17101832270462051750524193943439171060605095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-17101832270462051750524193943439171060605095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565070373485666878536827574544395999810143427439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH4)) = N3.frac (565070373485666878536827574544395999810143427439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565070373485666878536827574544395999810143427439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565070373485666878536827574544395999810143427439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH4)) = q11EdgeS003G021082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 3 2 q11EdgeS003G021082P06AtanH4 q11EdgeS003G021082P06AtanH3 q11EdgeS003G021082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4bd4a241a46ebbc : q11EdgeS003G021082P06AtanH2 = N3.frac (298873739996479126822698825733045801986578941906895602561762706510347453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanH2_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 2 4 = q11EdgeS003G021082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH2 = N3.frac (298873739996479126822698825733045801986578941906895602561762706510347453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f4bd4a241a46ebbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH3 = N3.frac (565070373485666878536827574544395999810143427439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78f9250fdd4e5b70
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-20581029059610456649 : Int) * (565070373485666878536827574544395999810143427439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-11629729777433444113807510365572584541943090046853021742824786591911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH3) = N3.frac (-11629729777433444113807510365572584541943090046853021742824786591911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-11629729777433444113807510365572584541943090046853021742824786591911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298873739996479126822698825733045801986578941906895602561762706510347453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH3)) = N3.frac (298873739996479126822698825733045801986578941906895602561762706510347453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298873739996479126822698825733045801986578941906895602561762706510347453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298873739996479126822698825733045801986578941906895602561762706510347453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH3)) = q11EdgeS003G021082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 2 3 q11EdgeS003G021082P06AtanH3 q11EdgeS003G021082P06AtanH2 q11EdgeS003G021082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1b6745d8bf85b331 : q11EdgeS003G021082P06AtanH1 = N3.frac (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanH1_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 1 5 = q11EdgeS003G021082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH1 = N3.frac (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b6745d8bf85b331
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH2 = N3.frac (298873739996479126822698825733045801986578941906895602561762706510347453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f4bd4a241a46ebbc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20581029059610456649 : Int) * (298873739996479126822698825733045801986578941906895602561762706510347453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-6151129128021996928617258792775623369556971240227535792653402264484638891729113916984064997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH2) = N3.frac (-6151129128021996928617258792775623369556971240227535792653402264484638891729113916984064997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-6151129128021996928617258792775623369556971240227535792653402264484638891729113916984064997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH2)) = N3.frac (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH2)) = q11EdgeS003G021082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 1 4 q11EdgeS003G021082P06AtanH2 q11EdgeS003G021082P06AtanH1 q11EdgeS003G021082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec1a4d2abd099e0a : q11EdgeS003G021082P06AtanH0 = N3.frac (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanH0_exact : hsum (-q11EdgeS003G021082P06AtanDown ^ 2) 0 6 = q11EdgeS003G021082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge8 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (-20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P06AtanH0 = N3.frac (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec1a4d2abd099e0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P06AtanH1 = N3.frac (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1b6745d8bf85b331
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-20581029059610456649 : Int) * (37638273713533280877312259063012532792861578943706274375963222101804481780734733216352199443483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-774634405051800829744880930187136871285301094618774248695150057088334170577247911497406028722050606848545297068467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH1) = N3.frac (-774634405051800829744880930187136871285301094618774248695150057088334170577247911497406028722050606848545297068467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-774634405051800829744880930187136871285301094618774248695150057088334170577247911497406028722050606848545297068467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH1)) = N3.frac (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P06AtanDown ^ 2)) * q11EdgeS003G021082P06AtanH1)) = q11EdgeS003G021082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P06AtanDown ^ 2) 0 5 q11EdgeS003G021082P06AtanH1 q11EdgeS003G021082P06AtanH0 q11EdgeS003G021082P06AtanH1_exact hBridge33
theorem q11EdgeS003G021082P06AtanP0_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e76b9dfc44902da : q11EdgeS003G021082P06AtanP1 = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP1_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP1 = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e76b9dfc44902da
  have hBridge2 : q11EdgeS003G021082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP0 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20581029059610456649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (20581029059610456649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP0 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 0 q11EdgeS003G021082P06AtanP0 q11EdgeS003G021082P06AtanP1 q11EdgeS003G021082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ba32ff6c2a96305 : q11EdgeS003G021082P06AtanP2 = N3.frac (423578757152530077546030183902308309201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP2_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP2 = N3.frac (423578757152530077546030183902308309201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ba32ff6c2a96305
  have hBridge2 : q11EdgeS003G021082P06AtanP1 = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e76b9dfc44902da
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20581029059610456649 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (423578757152530077546030183902308309201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP1 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (423578757152530077546030183902308309201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423578757152530077546030183902308309201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (423578757152530077546030183902308309201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP1 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 1 q11EdgeS003G021082P06AtanP1 q11EdgeS003G021082P06AtanP2 q11EdgeS003G021082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_200895cb67b7cb07 : q11EdgeS003G021082P06AtanP3 = N3.frac (8717686709989902090025288917994981058160794945658698327449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP3_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP3 = N3.frac (8717686709989902090025288917994981058160794945658698327449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_200895cb67b7cb07
  have hBridge2 : q11EdgeS003G021082P06AtanP2 = N3.frac (423578757152530077546030183902308309201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ba32ff6c2a96305
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423578757152530077546030183902308309201 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (8717686709989902090025288917994981058160794945658698327449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP2 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (8717686709989902090025288917994981058160794945658698327449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8717686709989902090025288917994981058160794945658698327449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (8717686709989902090025288917994981058160794945658698327449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP2 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 2 q11EdgeS003G021082P06AtanP2 q11EdgeS003G021082P06AtanP3 q11EdgeS003G021082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_feccd867692667ab : q11EdgeS003G021082P06AtanP4 = N3.frac (179418963510882050327387575719840307372297941806725309159045512419167421258401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP4_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP4 = N3.frac (179418963510882050327387575719840307372297941806725309159045512419167421258401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_feccd867692667ab
  have hBridge2 : q11EdgeS003G021082P06AtanP3 = N3.frac (8717686709989902090025288917994981058160794945658698327449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_200895cb67b7cb07
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8717686709989902090025288917994981058160794945658698327449 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (179418963510882050327387575719840307372297941806725309159045512419167421258401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP3 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (179418963510882050327387575719840307372297941806725309159045512419167421258401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179418963510882050327387575719840307372297941806725309159045512419167421258401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (179418963510882050327387575719840307372297941806725309159045512419167421258401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP3 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 3 q11EdgeS003G021082P06AtanP3 q11EdgeS003G021082P06AtanP4 q11EdgeS003G021082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf24e8a7baf2fdbd : q11EdgeS003G021082P06AtanP5 = N3.frac (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP5_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP5 = N3.frac (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cf24e8a7baf2fdbd
  have hBridge2 : q11EdgeS003G021082P06AtanP4 = N3.frac (179418963510882050327387575719840307372297941806725309159045512419167421258401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_feccd867692667ab
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179418963510882050327387575719840307372297941806725309159045512419167421258401 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP4 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP4 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 4 q11EdgeS003G021082P06AtanP4 q11EdgeS003G021082P06AtanP5 q11EdgeS003G021082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ef2b53077f07583 : q11EdgeS003G021082P06AtanP6 = N3.frac (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanP6_exact : (q11EdgeS003G021082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P06AtanP6 = N3.frac (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ef2b53077f07583
  have hBridge2 : q11EdgeS003G021082P06AtanP5 = N3.frac (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cf24e8a7baf2fdbd
  have hBridge3 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4536631907 : Int) * (-4536631907 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20581029059610456649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P06AtanDown ^ 2) = (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanDown) := pow_two q11EdgeS003G021082P06AtanDown
  have hBridge10 : (q11EdgeS003G021082P06AtanDown ^ 2) = N3.frac (20581029059610456649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3692626901862651639741370490922702581266923348783727546418005081695150017055138156226033837558249 : Int) * (20581029059610456649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P06AtanP5 * (q11EdgeS003G021082P06AtanDown ^ 2)) = N3.frac (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P06AtanP5 * (q11EdgeS003G021082P06AtanDown ^ 2)) = q11EdgeS003G021082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P06AtanDown ^ 2) 5 q11EdgeS003G021082P06AtanP5 q11EdgeS003G021082P06AtanP6 q11EdgeS003G021082P06AtanP5_exact hBridge19
def q11EdgeS003G021082P06AtanSeries : QI := ⟨((-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603 : Rat) / (45045 * 2 ^ 494)), ((-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G021082P06AtanShifted : QI := ⟨((50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G021082P06AtanPositive : QI := ⟨((294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G021082P06AtanValue : QI := ⟨((368974204445 : Rat) / 274877906944), ((737948408891 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b90a7c491d85ff8b : q11EdgeS003G021082P06AtanSeries.lo = N3.frac (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a4b8a40c614f737 : q11EdgeS003G021082P06AtanSeries.hi = N3.frac (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanSeries_exact : atser q11EdgeS003G021082P06AtanRatio = q11EdgeS003G021082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P06AtanRatio q11EdgeS003G021082P06AtanDown q11EdgeS003G021082P06AtanUp q11EdgeS003G021082P06AtanH0 q11EdgeS003G021082P06AtanP6 q11EdgeS003G021082P06AtanSeries
    q11EdgeS003G021082P06AtanDown_exact q11EdgeS003G021082P06AtanUp_exact q11EdgeS003G021082P06AtanH0_exact q11EdgeS003G021082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06AtanDown = N3.frac (-4536631907) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G021082P06AtanUp = N3.frac (-18146527627) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G021082P06AtanH0 = N3.frac (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ec1a4d2abd099e0a
  have hBridge7 : q11EdgeS003G021082P06AtanP6 = N3.frac (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2ef2b53077f07583
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4536631907 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4536631906 rfl
  have hBridge11 : q11EdgeS003G021082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-4536631907 : Int) * (8532222332501627603579434740757164227791295734665554519778857140299875786969287425122904629794792492855336828853751373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-38707552071244846915830411053943224574637008366756760608276825886679192043301604161866442540045078485531590593010126715396858311 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) = N3.frac (-38707552071244846915830411053943224574637008366756760608276825886679192043301604161866442540045078485531590593010126715396858311) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P06AtanDown) = N3.frac (4536631907) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4536631907) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4536631907 : Int) * (75998061573534563268829471496416109804425016412627345141206106490892878815812736517511456670185391377194110026847601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) = N3.frac (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat)) = N3.frac (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-38707552071244846915830411053943224574637008366756760608276825886679192043301604161866442540045078485531590593010126715396858311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) - (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat))) = N3.frac (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-38707552071244846915830411053943224574637008366756760608276825886679192043301604161866442540045078485531590593010126715396858311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (344775231004647526492681998932588359887570059246523891668297043169824438954900436622326538568011022127061471680265453323005107 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-38020579279317061124501364533242792674102533140163838092054838941922914087943623491811091505989084765652266277148815352626559753673385115038094541815093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) + (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat))) = N3.frac (-38020579279317061124501364533242792674102533140163838092054838941922914087943623491811091505989084765652266277148815352626559753673385115038094541815093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18146527627 : Int) * 274877906944 - (-4536631907 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G021082P06AtanUp - q11EdgeS003G021082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-38020579279317061124501364533242792674102533140163838092054838941922914087943623491811091505989084765652266277148815352626559753673385115038094541815093 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) + (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P06AtanUp - q11EdgeS003G021082P06AtanDown)) = N3.frac (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P06AtanSeries.lo = N3.frac (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b90a7c491d85ff8b
  have hBridge53 : q11EdgeS003G021082P06AtanSeries.hi = N3.frac (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a4b8a40c614f737
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) - (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat))) = q11EdgeS003G021082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P06AtanDown * q11EdgeS003G021082P06AtanH0) + (((-q11EdgeS003G021082P06AtanDown) * q11EdgeS003G021082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P06AtanUp - q11EdgeS003G021082P06AtanDown)) = q11EdgeS003G021082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6aac7dc089d3d994 : q11EdgeS003G021082P06AtanShifted.lo = N3.frac (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d84827badc34668a : q11EdgeS003G021082P06AtanShifted.hi = N3.frac (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanShifted_exact : atanS q11EdgeS003G021082P06AtanReduced = q11EdgeS003G021082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P06AtanReduced q11EdgeS003G021082P06AtanRatio q11EdgeS003G021082P06AtanIndex q11EdgeS003G021082P06AtanSeries q11EdgeS003G021082P06AtanShifted
    q11EdgeS003G021082P06AtanIndex_exact q11EdgeS003G021082P06AtanRatio_exact q11EdgeS003G021082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P06AtanSeries.lo = N3.frac (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b90a7c491d85ff8b
  have hBridge9 : q11EdgeS003G021082P06AtanSeries.hi = N3.frac (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a4b8a40c614f737
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-38020579279317061124503753825593654881461127426416440929388859802433492498512884790320258389351042225678059000061091669009900289672129354629622967206603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P06AtanSeries.lo) = N3.frac (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-38020579277221672303004045340615958054818362628166412486156583452298611622529742100894738900790475109370571569265004294338287114632356882694993922325813 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P06AtanSeries.hi) = N3.frac (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P06AtanShifted.lo = N3.frac (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6aac7dc089d3d994
  have hBridge21 : q11EdgeS003G021082P06AtanShifted.hi = N3.frac (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d84827badc34668a
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P06AtanSeries.lo) = q11EdgeS003G021082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P06AtanSeries.hi) = q11EdgeS003G021082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ab6d39d0b54e5a9 : q11EdgeS003G021082P06AtanPositive.lo = N3.frac (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8cfd21a2cd45f88 : q11EdgeS003G021082P06AtanPositive.hi = N3.frac (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G021082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P06AtanPositive_exact : atanP q11EdgeS003G021082P06AtanMagnitude = q11EdgeS003G021082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P06AtanMagnitude q11EdgeS003G021082P06AtanReduced q11EdgeS003G021082P06AtanShifted q11EdgeS003G021082P06AtanPositive
    q11EdgeS003G021082P06AtanReduced_exact q11EdgeS003G021082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06AtanMagnitude = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (6918464007881632476921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5309669472031632476920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P06AtanShifted.lo = N3.frac (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6aac7dc089d3d994
  have hBridge24 : q11EdgeS003G021082P06AtanShifted.hi = N3.frac (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d84827badc34668a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (50200160429452080614387831618163977817572080129229743857186197479547592657060074993229982085221357732415660357983430066354986340485805782734262198276206384226988374747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P06AtanShifted.hi) = N3.frac (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (50200160429252248763753493503151427436783895118565280474241638965881421697963716498061573421671378066401476302970085931224481636106370414850465742543340193763424027941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P06AtanShifted.lo) = N3.frac (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P06AtanPositive.lo = N3.frac (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ab6d39d0b54e5a9
  have hBridge46 : q11EdgeS003G021082P06AtanPositive.hi = N3.frac (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8cfd21a2cd45f88
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P06AtanShifted.hi) = q11EdgeS003G021082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P06AtanShifted.lo) = q11EdgeS003G021082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P06AtanValue_exact : atanI q11EdgeS003G021082P06AtanArgument = q11EdgeS003G021082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P06AtanArgument q11EdgeS003G021082P06AtanMagnitude q11EdgeS003G021082P06AtanPositive q11EdgeS003G021082P06AtanValue
    q11EdgeS003G021082P06AtanMagnitude_exact q11EdgeS003G021082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06AtanArgument = N3.frac (6918464007881632476921) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (6918464007881632476921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6918464007881632476921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P06AtanPositive.lo = N3.frac (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6ab6d39d0b54e5a9
  have hBridge10 : q11EdgeS003G021082P06AtanPositive.hi = N3.frac (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a8cfd21a2cd45f88
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1475896817780 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4545082691571700166223899753237598014566053405097197872025139398351056487609615425878148498587689985038876181234384544729097350293368084991434235317645503177601056768 rfl
  have hInt13 : (294931191793415183685794162639187755284770895217990059444621777196832224384466684461506220090692204915384141855891820368672929129216260629939684599252879254050019558693 : Int) * 1099511627776 < ((1475896817780 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215172360197465596806563674021814239864255201807939716956804118799031552848540919508995583395935741016358630244333992530779424625446539433167692292682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P06AtanPositive.lo) = N3.frac (1475896817780) 1099511627776 := root129_rdn_cert (1475896817780 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1475896817782 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4545084382895418599773670528435611168437529355595517143135373301220340673015642871749125055101450737684042974865111277899760977666581326863806292381535917718963748863 rfl
  have hInt17 : (294931191793615015537527087968645492150423018097529782016960441986563579917707189247661541800922937256072694570377781658810421365723537883201023664864444982104379538139 : Int) * 1099511627776 ≤ (1475896817782 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215172358506141878373013903246616226710383725857441397685693884896162268663134892063124606839421980263713463450703265797608760998073326191295320235618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G021082P06AtanPositive.hi) = N3.frac (1475896817782) 1099511627776 := root129_rup_cert (1475896817782 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P06AtanValue.lo = N3.frac (368974204445) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G021082P06AtanValue.hi = N3.frac (737948408891) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1475896817780 : Int) * 274877906944 = (368974204445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P06AtanPositive.lo) = q11EdgeS003G021082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1475896817782 : Int) * 549755813888 = (737948408891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P06AtanPositive.hi) = q11EdgeS003G021082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P06 : EV := ⟨⟨((-132903041863 : Rat) / 274877906944), ((-531612167449 : Rat) / 1099511627776)⟩, ⟨((91132248625 : Rat) / 274877906944), ((364528994501 : Rat) / 1099511627776)⟩, ⟨((368974204445 : Rat) / 274877906944), ((737948408891 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G021082P06AtU_exact : edge q11EdgeS003G021082P06U q11EdgeS003G021082Y = q11EdgeS003G021082P06 := by
  refine q11Edge082_exact q11EdgeS003G021082P06U q11EdgeS003G021082Y q11EdgeS003G021082P06LogArgument q11EdgeS003G021082P06AtanArgument q11EdgeS003G021082P06LogValue q11EdgeS003G021082P06AtanValue q11EdgeS003G021082P06
    q11EdgeS003G021082P06LogArgument_exact q11EdgeS003G021082P06AtanArgument_exact q11EdgeS003G021082P06LogValue_exact q11EdgeS003G021082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P06U = N3.frac (6918464007881632476921) (5098709782749406645000) := rfl
  have hBridge5 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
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
  have hInt17 : 0 < (5098709782749406645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5098709782749406644999 rfl
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (6918464007881632476921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6918464007881632476921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P06LogValue.lo = N3.frac (91132248625) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G021082P06LogValue.hi = N3.frac (364528994501) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (91132248625 : Int) * (274877906944 : Int) = (91132248625 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) = N3.frac (91132248625) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (364528994501 : Int) * (1099511627776 : Int) = (364528994501 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) = N3.frac (364528994501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P06AtanValue.lo = N3.frac (368974204445) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G021082P06AtanValue.hi = N3.frac (737948408891) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((91132248625 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183745658319 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) - (1 : Rat)) = N3.frac (-183745658319) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6918464007881632476921 : Int) * (-183745658319 : Int) * (1401522673197053856235525242880000 : Int) = (-1271237723684517764100259719155799 : Int) * 5098709782749406645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1271237723684517764100259719155799) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (368974204445 : Int) * (2189879176870396650368008192 : Int) = (927505756219869971645703125 : Int) * 1019741956549881329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.lo) = N3.frac (927505756219869971645703125) (2189879176870396650368008192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2189879176870396650368008192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1401522673197053856235525242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1271237723684517764100259719155799 : Int) * 2189879176870396650368008192 + (927505756219869971645703125 : Int) * 1401522673197053856235525242880000) * (1401522673197053856235525242880000 : Int) = (-677634039703800982247009719155799 : Int) * 1401522673197053856235525242880000 * 2189879176870396650368008192 := rfl
  have hBridge57 : ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.lo)) = N3.frac (-677634039703800982247009719155799) (1401522673197053856235525242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((364528994501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-734982633275 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) - (1 : Rat)) = N3.frac (-734982633275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (224243627711528616997684038860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6918464007881632476921 : Int) * (-734982633275 : Int) * (224243627711528616997684038860800 : Int) = (-203398035789246103695726289765851 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) - (1 : Rat))) = N3.frac (-203398035789246103695726289765851) (224243627711528616997684038860800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (737948408891 : Int) * (4379758353740793300736016384 : Int) = (1855011512442253684753671875 : Int) * 1019741956549881329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.hi) = N3.frac (1855011512442253684753671875) (4379758353740793300736016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (224243627711528616997684038860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4379758353740793300736016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224243627711528616997684038860800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203398035789246103695726289765851 : Int) * 4379758353740793300736016384 + (1855011512442253684753671875 : Int) * 224243627711528616997684038860800) * (224243627711528616997684038860800 : Int) = (-108421446352202715036338289765851 : Int) * 224243627711528616997684038860800 * 4379758353740793300736016384 := rfl
  have hBridge77 : ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.hi)) = N3.frac (-108421446352202715036338289765851) (224243627711528616997684038860800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1401522673197053856235525242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-531612167452 : Int) * 1401522673197053856235525242880000 ≤ (-677634039703800982247009719155799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254035929385045351610363701886976 rfl
  have hInt80 : (-677634039703800982247009719155799 : Int) * 1099511627776 < ((-531612167452 : Int)+1) * 1401522673197053856235525242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147486743812008504625161540993023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.lo))) = N3.frac (-531612167452) 1099511627776 := root129_rdn_cert (-531612167452 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (224243627711528616997684038860800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-531612167449 : Int)-1) * 224243627711528616997684038860800 < (-108421446352202715036338289765851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37946822108739558013121933082623 rfl
  have hInt84 : (-108421446352202715036338289765851 : Int) * 1099511627776 ≤ (-531612167449 : Int) * 224243627711528616997684038860800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186296805602789058984562105778176 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.hi))) = N3.frac (-531612167449) 1099511627776 := root129_rup_cert (-531612167449 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P06.g.lo = N3.frac (-132903041863) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-531612167452 : Int) * 274877906944 = (-132903041863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.lo))) = q11EdgeS003G021082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P06.g.hi = N3.frac (-531612167449) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-531612167449 : Int) * 1099511627776 = (-531612167449 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P06AtanValue.hi))) = q11EdgeS003G021082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P06.l.lo = N3.frac (91132248625) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (91132248625 : Int) * 274877906944 = (91132248625 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.lo) = q11EdgeS003G021082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P06.l.hi = N3.frac (364528994501) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (364528994501 : Int) * 1099511627776 = (364528994501 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P06LogValue.hi) = q11EdgeS003G021082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P06.a.lo = N3.frac (368974204445) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (368974204445 : Int) * 274877906944 = (368974204445 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G021082P06AtanValue.lo = q11EdgeS003G021082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P06.a.hi = N3.frac (737948408891) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (737948408891 : Int) * 549755813888 = (737948408891 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G021082P06AtanValue.hi = q11EdgeS003G021082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P06_exact : edge (q11EdgeS003G021082X - pinnedEdge 6) q11EdgeS003G021082Y = q11EdgeS003G021082P06 := by
  rw [q11EdgeS003G021082P06U_exact]
  exact q11EdgeS003G021082P06AtU_exact

end Li2Lean.P0.Q11Data
end
