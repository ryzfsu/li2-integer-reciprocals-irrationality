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
def q11EdgeS003G021082P04U : Rat := ((8193141453568984138171 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082P04LogArgument : Rat := ((69715786736771303201642842354416195619225241 : Rat) / 25996841448704501507676213099570156025000000)
def q11EdgeS003G021082P04AtanArgument : Rat := ((8193141453568984138171 : Rat) / 1608794535850000000000)
theorem q11EdgeS003G021082P04U_exact : q11EdgeS003G021082X - pinnedEdge 4 = q11EdgeS003G021082P04U := by
  have hBridge1 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12017173790631039121921 : Int) * 32 - (24 : Int) * 5098709782749406645000) * (5098709782749406645000 : Int) = (8193141453568984138171 : Int) * 5098709782749406645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G021082X - pinnedEdge 4) = N3.frac (8193141453568984138171) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082P04U = N3.frac (8193141453568984138171) (5098709782749406645000) := rfl
  have hInt9 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8193141453568984138171 : Int) * 5098709782749406645000 = (8193141453568984138171 : Int) * 5098709782749406645000 := rfl
  have hBridge12 : (q11EdgeS003G021082X - pinnedEdge 4) = q11EdgeS003G021082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G021082P04LogArgument_exact : q11EdgeS003G021082P04U ^ 2 + q11EdgeS003G021082Y ^ 2 = q11EdgeS003G021082P04LogArgument := by
  have hBridge1 : q11EdgeS003G021082P04U = N3.frac (8193141453568984138171) (5098709782749406645000) := rfl
  have hInt2 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8193141453568984138171 : Int) * (8193141453568984138171 : Int) * (25996841448704501507676213099570156025000000 : Int) = (67127566878190486266420342354416195619225241 : Int) * 5098709782749406645000 * 5098709782749406645000 := rfl
  have hBridge6 : (q11EdgeS003G021082P04U * q11EdgeS003G021082P04U) = N3.frac (67127566878190486266420342354416195619225241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04U ^ 2) = (q11EdgeS003G021082P04U * q11EdgeS003G021082P04U) := pow_two q11EdgeS003G021082P04U
  have hBridge8 : (q11EdgeS003G021082P04U ^ 2) = N3.frac (67127566878190486266420342354416195619225241) (25996841448704501507676213099570156025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((67127566878190486266420342354416195619225241 : Int) * 1039873657948180060307048523982806241 + (103528794343232677408900000000000000 : Int) * 25996841448704501507676213099570156025000000) * (25996841448704501507676213099570156025000000 : Int) = (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 * 1039873657948180060307048523982806241 := rfl
  have hBridge21 : ((q11EdgeS003G021082P04U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G021082P04LogArgument = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := rfl
  have hInt23 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 = (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 := rfl
  have hBridge26 : ((q11EdgeS003G021082P04U ^ 2) + (q11EdgeS003G021082Y ^ 2)) = q11EdgeS003G021082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G021082P04AtanArgument_exact : q11EdgeS003G021082P04U / q11EdgeS003G021082Y = q11EdgeS003G021082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G021082P04U = N3.frac (8193141453568984138171) (5098709782749406645000) := rfl
  have hBridge2 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := rfl
  have hInt3 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321758907170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8193141453568984138171 : Int) * 1019741956549881329 * (1608794535850000000000 : Int) = (8193141453568984138171 : Int) * 5098709782749406645000 * (321758907170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G021082P04U / q11EdgeS003G021082Y) = N3.frac (8193141453568984138171) (1608794535850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G021082P04AtanArgument = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hInt10 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8193141453568984138171 : Int) * 1608794535850000000000 = (8193141453568984138171 : Int) * 1608794535850000000000 := rfl
  have hBridge13 : (q11EdgeS003G021082P04U / q11EdgeS003G021082Y) = q11EdgeS003G021082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G021082P04LogK : Int := 2
def q11EdgeS003G021082P04LogDown : Rat := ((737140685993 : Rat) / 1099511627776)
def q11EdgeS003G021082P04LogUp : Rat := ((368570342997 : Rat) / 549755813888)
def q11EdgeS003G021082P04LogY : Rat := ((-362370941783 : Rat) / 1836652313769)
theorem q11EdgeS003G021082P04LogK_exact : logRed q11EdgeS003G021082P04LogArgument = q11EdgeS003G021082P04LogK := by
  have hBridge1 : q11EdgeS003G021082P04LogArgument = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := rfl
  have hInt2 : (25996841448704501507676213099570156025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9929800354054531191770854785240596056368361 : Int) * 69715786736771303201642842354416195619225241 + (-26628767390373856524458030741375509060726837 : Int) * 25996841448704501507676213099570156025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G021082P04LogArgument.num = (69715786736771303201642842354416195619225241 : Int) ∧ q11EdgeS003G021082P04LogArgument.den = (25996841448704501507676213099570156025000000 : Nat) := N3.canonical hInt2 (9929800354054531191770854785240596056368361) (-26628767390373856524458030741375509060726837) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69715786736771303201642842354416195619225241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69715786736771303201642842354416195619225241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69715786736771303201642842354416195619225241 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (69715786736771303201642842354416195619225241 : Int) * 1 * (51993682897409003015352426199140312050000000 : Int) = (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G021082P04LogArgument / pow2z (1 : Int)) = N3.frac (69715786736771303201642842354416195619225241) (51993682897409003015352426199140312050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51993682897409003015352426199140312050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51993682897409003015352426199140312049999999 rfl
  have hInt41 : (4 : Int) * 51993682897409003015352426199140312050000000 < (69715786736771303201642842354416195619225241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172628620677897543518822266687338657675722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G021082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G021082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G021082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69715786736771303201642842354416195619225241 : Int) - (Nat.log2 25996841448704501507676213099570156025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G021082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G021082P04LogDown_exact : rdn (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK) = q11EdgeS003G021082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogArgument = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69715786736771303201642842354416195619225241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK) = N3.frac (69715786736771303201642842354416195619225241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (737140685993 : Int) * 103987365794818006030704852398280624100000000 ≤ (69715786736771303201642842354416195619225241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718167820976036301117044677416780595894016 rfl
  have hInt18 : (69715786736771303201642842354416195619225241 : Int) * 1099511627776 < ((737140685993 : Int)+1) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69269197973841969729587807720863843504105983 rfl
  have hBridge19 : (rdn (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK)) = N3.frac (737140685993) 1099511627776 := root129_rdn_cert (737140685993 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P04LogDown = N3.frac (737140685993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737140685993 : Int) * 1099511627776 = (737140685993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK)) = q11EdgeS003G021082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P04LogUp_exact : rup (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK) = q11EdgeS003G021082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G021082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G021082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G021082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogArgument = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := rfl
  have hInt10 : (25996841448704501507676213099570156025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103987365794818006030704852398280624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69715786736771303201642842354416195619225241 : Int) * 1 * (103987365794818006030704852398280624100000000 : Int) = (69715786736771303201642842354416195619225241 : Int) * 25996841448704501507676213099570156025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK) = N3.frac (69715786736771303201642842354416195619225241) (103987365794818006030704852398280624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103987365794818006030704852398280624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((737140685994 : Int)-1) * 103987365794818006030704852398280624100000000 < (69715786736771303201642842354416195619225241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34718167820976036301117044677416780595894015 rfl
  have hInt18 : (69715786736771303201642842354416195619225241 : Int) * 1099511627776 ≤ (737140685994 : Int) * 103987365794818006030704852398280624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69269197973841969729587807720863843504105984 rfl
  have hBridge19 : (rup (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK)) = N3.frac (737140685994) 1099511627776 := root129_rup_cert (737140685994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G021082P04LogUp = N3.frac (368570342997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737140685994 : Int) * 549755813888 = (368570342997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G021082P04LogArgument / pow2z q11EdgeS003G021082P04LogK)) = q11EdgeS003G021082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G021082P04LogY_exact : logCoordinate q11EdgeS003G021082P04LogDown = q11EdgeS003G021082P04LogY := by
  have hBridge1 : q11EdgeS003G021082P04LogDown = N3.frac (737140685993) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((737140685993 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-362370941783 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G021082P04LogDown - (1 : Rat)) = N3.frac (-362370941783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((737140685993 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1836652313769 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G021082P04LogDown + (1 : Rat)) = N3.frac (1836652313769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-362370941783 : Int) * 1099511627776 * (1836652313769 : Int) = (-362370941783 : Int) * 1099511627776 * (1836652313769 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G021082P04LogDown - (1 : Rat)) / (q11EdgeS003G021082P04LogDown + (1 : Rat))) = N3.frac (-362370941783) (1836652313769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G021082P04LogDown = ((q11EdgeS003G021082P04LogDown - (1 : Rat)) / (q11EdgeS003G021082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G021082P04LogDown = N3.frac (-362370941783) (1836652313769) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt23 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-362370941783 : Int) * 1836652313769 = (-362370941783 : Int) * 1836652313769 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G021082P04LogDown = q11EdgeS003G021082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G021082P04LogH0 : Rat := ((2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284 : Rat) / 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895)
def q11EdgeS003G021082P04LogH1 : Rat := ((270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701 : Rat) / 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695)
def q11EdgeS003G021082P04LogH2 : Rat := ((48260247822880658156742561518413826008638188405631487015352619674670277024 : Rat) / 234575084599077619400905487415255043859335112936976001885583043138358116495)
def q11EdgeS003G021082P04LogH3 : Rat := ((2048896883108694254087077881694090972160799857705 : Rat) / 13907785270509454753668454931179985660964132367059)
def q11EdgeS003G021082P04LogH4 : Rat := ((472691644857302702145812 : Rat) / 4122912104267025944093219)
def q11EdgeS003G021082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P04LogP1 : Rat := ((131312699448698375219089 : Rat) / 3373291721673021226985361)
def q11EdgeS003G021082P04LogP2 : Rat := ((17243025036504190575196817746672381608749989921 : Rat) / 11379097039507735707546917670965442813516108300321)
def q11EdgeS003G021082P04LogP3 : Rat := ((2264228164204856106980959698530442734835278081276018452098504916801969 : Rat) / 38385013843485428629239079758859916267891200298777891217640861604458600881)
def q11EdgeS003G021082P04LogP4 : Rat := ((297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241 : Rat) / 129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041)
def q11EdgeS003G021082P04LogP5 : Rat := ((39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449 : Rat) / 436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801)
def q11EdgeS003G021082P04LogP6 : Rat := ((5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961 : Rat) / 1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161)
theorem q11EdgeS003G021082P04LogH6_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 6 0 = q11EdgeS003G021082P04LogH6 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G021082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G021082P04LogH5_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 5 1 = q11EdgeS003G021082P04LogH5 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3373291721673021226985361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH6)) = q11EdgeS003G021082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 5 0 q11EdgeS003G021082P04LogH6 q11EdgeS003G021082P04LogH5 q11EdgeS003G021082P04LogH6_exact hBridge32
theorem q11EdgeS003G021082P04LogH4_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 4 2 = q11EdgeS003G021082P04LogH4 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH4 = N3.frac (472691644857302702145812) (4122912104267025944093219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37106208938403233496838971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (1 : Int) * (37106208938403233496838971 : Int) = (131312699448698375219089 : Int) * 3373291721673021226985361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH5) = N3.frac (131312699448698375219089) (37106208938403233496838971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37106208938403233496838971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4122912104267025944093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37106208938403233496838971 + (131312699448698375219089 : Int) * 9) * (4122912104267025944093219 : Int) = (472691644857302702145812 : Int) * 9 * 37106208938403233496838971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH5)) = N3.frac (472691644857302702145812) (4122912104267025944093219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4122912104267025944093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4122912104267025944093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (472691644857302702145812 : Int) * 4122912104267025944093219 = (472691644857302702145812 : Int) * 4122912104267025944093219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH5)) = q11EdgeS003G021082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 4 1 q11EdgeS003G021082P04LogH5 q11EdgeS003G021082P04LogH4 q11EdgeS003G021082P04LogH5_exact hBridge32
theorem q11EdgeS003G021082P04LogH3_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 3 3 = q11EdgeS003G021082P04LogH3 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH3 = N3.frac (2048896883108694254087077881694090972160799857705) (13907785270509454753668454931179985660964132367059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH4 = N3.frac (472691644857302702145812) (4122912104267025944093219) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4122912104267025944093219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (472691644857302702145812 : Int) * (13907785270509454753668454931179985660964132367059 : Int) = (62070415893057860705870034382664449165923805268 : Int) * 3373291721673021226985361 * 4122912104267025944093219 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH4) = N3.frac (62070415893057860705870034382664449165923805268) (13907785270509454753668454931179985660964132367059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13907785270509454753668454931179985660964132367059 + (62070415893057860705870034382664449165923805268 : Int) * 7) * (13907785270509454753668454931179985660964132367059 : Int) = (2048896883108694254087077881694090972160799857705 : Int) * 7 * 13907785270509454753668454931179985660964132367059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH4)) = N3.frac (2048896883108694254087077881694090972160799857705) (13907785270509454753668454931179985660964132367059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2048896883108694254087077881694090972160799857705 : Int) * 13907785270509454753668454931179985660964132367059 = (2048896883108694254087077881694090972160799857705 : Int) * 13907785270509454753668454931179985660964132367059 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH4)) = q11EdgeS003G021082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 3 2 q11EdgeS003G021082P04LogH4 q11EdgeS003G021082P04LogH3 q11EdgeS003G021082P04LogH4_exact hBridge32
theorem q11EdgeS003G021082P04LogH2_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 2 4 = q11EdgeS003G021082P04LogH2 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH2 = N3.frac (48260247822880658156742561518413826008638188405631487015352619674670277024) (234575084599077619400905487415255043859335112936976001885583043138358116495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH3 = N3.frac (2048896883108694254087077881694090972160799857705) (13907785270509454753668454931179985660964132367059) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13907785270509454753668454931179985660964132367059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46915016919815523880181097483051008771867022587395200377116608627671623299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (2048896883108694254087077881694090972160799857705 : Int) * (46915016919815523880181097483051008771867022587395200377116608627671623299 : Int) = (269046180613026855312292807072563447354233163647257327647202209399730745 : Int) * 3373291721673021226985361 * 13907785270509454753668454931179985660964132367059 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH3) = N3.frac (269046180613026855312292807072563447354233163647257327647202209399730745) (46915016919815523880181097483051008771867022587395200377116608627671623299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46915016919815523880181097483051008771867022587395200377116608627671623299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (234575084599077619400905487415255043859335112936976001885583043138358116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46915016919815523880181097483051008771867022587395200377116608627671623299 + (269046180613026855312292807072563447354233163647257327647202209399730745 : Int) * 5) * (234575084599077619400905487415255043859335112936976001885583043138358116495 : Int) = (48260247822880658156742561518413826008638188405631487015352619674670277024 : Int) * 5 * 46915016919815523880181097483051008771867022587395200377116608627671623299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH3)) = N3.frac (48260247822880658156742561518413826008638188405631487015352619674670277024) (234575084599077619400905487415255043859335112936976001885583043138358116495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (234575084599077619400905487415255043859335112936976001885583043138358116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (234575084599077619400905487415255043859335112936976001885583043138358116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48260247822880658156742561518413826008638188405631487015352619674670277024 : Int) * 234575084599077619400905487415255043859335112936976001885583043138358116495 = (48260247822880658156742561518413826008638188405631487015352619674670277024 : Int) * 234575084599077619400905487415255043859335112936976001885583043138358116495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH3)) = q11EdgeS003G021082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 2 3 q11EdgeS003G021082P04LogH3 q11EdgeS003G021082P04LogH2 q11EdgeS003G021082P04LogH3_exact hBridge32
theorem q11EdgeS003G021082P04LogH1_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 1 5 = q11EdgeS003G021082P04LogH1 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH1 = N3.frac (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701) (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH2 = N3.frac (48260247822880658156742561518413826008638188405631487015352619674670277024) (234575084599077619400905487415255043859335112936976001885583043138358116495) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (234575084599077619400905487415255043859335112936976001885583043138358116495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (48260247822880658156742561518413826008638188405631487015352619674670277024 : Int) * (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) = (6337183417685627963255359370284440853663065202130435186326628058425173369823299829372472322911136 : Int) * 3373291721673021226985361 * 234575084599077619400905487415255043859335112936976001885583043138358116495 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH2) = N3.frac (6337183417685627963255359370284440853663065202130435186326628058425173369823299829372472322911136) (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 + (6337183417685627963255359370284440853663065202130435186326628058425173369823299829372472322911136 : Int) * 3) * (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) = (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701 : Int) * 3 * 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH2)) = N3.frac (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701) (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701 : Int) * 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 = (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701 : Int) * 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH2)) = q11EdgeS003G021082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 1 4 q11EdgeS003G021082P04LogH2 q11EdgeS003G021082P04LogH1 q11EdgeS003G021082P04LogH2_exact hBridge32
theorem q11EdgeS003G021082P04LogH0_exact : hsum (q11EdgeS003G021082P04LogY ^ 2) 0 6 = q11EdgeS003G021082P04LogH0 := by
  have hBridge1 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt2 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge6 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge8 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G021082P04LogH0 = N3.frac (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284) (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G021082P04LogH1 = N3.frac (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701) (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695) := rfl
  have hInt19 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (131312699448698375219089 : Int) * (270100580413958010969431872175397789965338124449056354007089302864063277875658532514496277288787701 : Int) * (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) = (35467636336817055270543558534504387582574228348077727019325682166933595342686935262023957876882411249411921053609083624389 : Int) * 3373291721673021226985361 * 791290190988817149018529538415340047335025177740777756462288024416914313517505698055371414897629695 := rfl
  have hBridge23 : ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH1) = N3.frac (35467636336817055270543558534504387582574228348077727019325682166933595342686935262023957876882411249411921053609083624389) (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 + (35467636336817055270543558534504387582574228348077727019325682166933595342686935262023957876882411249411921053609083624389 : Int) * 1) * (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) = (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284 : Int) * 1 * 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH1)) = N3.frac (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284) (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284 : Int) * 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 = (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284 : Int) * 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G021082P04LogY ^ 2) * q11EdgeS003G021082P04LogH1)) = q11EdgeS003G021082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 0 5 q11EdgeS003G021082P04LogH1 q11EdgeS003G021082P04LogH0 q11EdgeS003G021082P04LogH1_exact hBridge32
theorem q11EdgeS003G021082P04LogP0_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P04LogP0 := by
  have hBridge1 : q11EdgeS003G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G021082P04LogP1_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P04LogP1 := by
  have hBridge1 : q11EdgeS003G021082P04LogP1 = N3.frac (131312699448698375219089) (3373291721673021226985361) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (131312699448698375219089 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP0 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131312699448698375219089 : Int) * 3373291721673021226985361 = (131312699448698375219089 : Int) * 3373291721673021226985361 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP0 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 0 q11EdgeS003G021082P04LogP0 q11EdgeS003G021082P04LogP1 q11EdgeS003G021082P04LogP0_exact hBridge19
theorem q11EdgeS003G021082P04LogP2_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P04LogP2 := by
  have hBridge1 : q11EdgeS003G021082P04LogP2 = N3.frac (17243025036504190575196817746672381608749989921) (11379097039507735707546917670965442813516108300321) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP1 = N3.frac (131312699448698375219089) (3373291721673021226985361) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11379097039507735707546917670965442813516108300321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131312699448698375219089 : Int) * (131312699448698375219089 : Int) * (11379097039507735707546917670965442813516108300321 : Int) = (17243025036504190575196817746672381608749989921 : Int) * 3373291721673021226985361 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP1 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (17243025036504190575196817746672381608749989921) (11379097039507735707546917670965442813516108300321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11379097039507735707546917670965442813516108300321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11379097039507735707546917670965442813516108300321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17243025036504190575196817746672381608749989921 : Int) * 11379097039507735707546917670965442813516108300321 = (17243025036504190575196817746672381608749989921 : Int) * 11379097039507735707546917670965442813516108300321 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP1 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 1 q11EdgeS003G021082P04LogP1 q11EdgeS003G021082P04LogP2 q11EdgeS003G021082P04LogP1_exact hBridge19
theorem q11EdgeS003G021082P04LogP3_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P04LogP3 := by
  have hBridge1 : q11EdgeS003G021082P04LogP3 = N3.frac (2264228164204856106980959698530442734835278081276018452098504916801969) (38385013843485428629239079758859916267891200298777891217640861604458600881) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP2 = N3.frac (17243025036504190575196817746672381608749989921) (11379097039507735707546917670965442813516108300321) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (11379097039507735707546917670965442813516108300321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38385013843485428629239079758859916267891200298777891217640861604458600881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17243025036504190575196817746672381608749989921 : Int) * (131312699448698375219089 : Int) * (38385013843485428629239079758859916267891200298777891217640861604458600881 : Int) = (2264228164204856106980959698530442734835278081276018452098504916801969 : Int) * 11379097039507735707546917670965442813516108300321 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP2 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (2264228164204856106980959698530442734835278081276018452098504916801969) (38385013843485428629239079758859916267891200298777891217640861604458600881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38385013843485428629239079758859916267891200298777891217640861604458600881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38385013843485428629239079758859916267891200298777891217640861604458600881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2264228164204856106980959698530442734835278081276018452098504916801969 : Int) * 38385013843485428629239079758859916267891200298777891217640861604458600881 = (2264228164204856106980959698530442734835278081276018452098504916801969 : Int) * 38385013843485428629239079758859916267891200298777891217640861604458600881 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP2 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 2 q11EdgeS003G021082P04LogP2 q11EdgeS003G021082P04LogP3 q11EdgeS003G021082P04LogP2_exact hBridge19
theorem q11EdgeS003G021082P04LogP4_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P04LogP4 := by
  have hBridge1 : q11EdgeS003G021082P04LogP4 = N3.frac (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241) (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP3 = N3.frac (2264228164204856106980959698530442734835278081276018452098504916801969) (38385013843485428629239079758859916267891200298777891217640861604458600881) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (38385013843485428629239079758859916267891200298777891217640861604458600881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2264228164204856106980959698530442734835278081276018452098504916801969 : Int) * (131312699448698375219089 : Int) * (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 : Int) = (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241 : Int) * 38385013843485428629239079758859916267891200298777891217640861604458600881 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP3 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241) (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241 : Int) * 129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 = (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241 : Int) * 129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP3 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 3 q11EdgeS003G021082P04LogP3 q11EdgeS003G021082P04LogP4 q11EdgeS003G021082P04LogP3_exact hBridge19
theorem q11EdgeS003G021082P04LogP5_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P04LogP5 := by
  have hBridge1 : q11EdgeS003G021082P04LogP5 = N3.frac (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449) (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP4 = N3.frac (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241) (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297321912409510342718322146202919261469612707810376682992850539965333100654694030817601586241 : Int) * (131312699448698375219089 : Int) * (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 : Int) = (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449 : Int) * 129483849434533715293941197195237462291185938175763632875647131268222342211955477863606231528703041 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP4 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449) (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449 : Int) * 436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 = (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449 : Int) * 436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP4 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 4 q11EdgeS003G021082P04LogP4 q11EdgeS003G021082P04LogP5 q11EdgeS003G021082P04LogP4_exact hBridge19
theorem q11EdgeS003G021082P04LogP6_exact : (q11EdgeS003G021082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P04LogP6 := by
  have hBridge1 : q11EdgeS003G021082P04LogP6 = N3.frac (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961) (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161) := rfl
  have hBridge2 : q11EdgeS003G021082P04LogP5 = N3.frac (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449) (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801) := rfl
  have hBridge3 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hInt4 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge8 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge10 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge9.trans hBridge8
  have hInt11 : (436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39042142923742255385937463560669371106238324714345654400440406444705046881544690753785952435380988120556572302954449 : Int) * (131312699448698375219089 : Int) * (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 : Int) = (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961 : Int) * 436786797387868492517640545127647783319906886761760415818021801335485224254320709207570330933277930420672035749102623182801 * 3373291721673021226985361 := rfl
  have hBridge15 : (q11EdgeS003G021082P04LogP5 * (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961) (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961 : Int) * 1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 = (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961 : Int) * 1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 := rfl
  have hBridge19 : (q11EdgeS003G021082P04LogP5 * (q11EdgeS003G021082P04LogY ^ 2)) = q11EdgeS003G021082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04LogY ^ 2) 5 q11EdgeS003G021082P04LogP5 q11EdgeS003G021082P04LogP6 q11EdgeS003G021082P04LogP5_exact hBridge19
def q11EdgeS003G021082P04LogPositive : QI := ⟨((542307578309 : Rat) / 549755813888), ((542307579881 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P04LogPositive_exact : logPos q11EdgeS003G021082P04LogArgument q11EdgeS003G021082P04LogK = q11EdgeS003G021082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G021082P04LogArgument q11EdgeS003G021082P04LogK q11EdgeS003G021082P04LogDown q11EdgeS003G021082P04LogUp q11EdgeS003G021082P04LogY q11EdgeS003G021082P04LogH0 q11EdgeS003G021082P04LogP6 q11EdgeS003G021082P04LogPositive
    q11EdgeS003G021082P04LogDown_exact q11EdgeS003G021082P04LogUp_exact q11EdgeS003G021082P04LogY_exact q11EdgeS003G021082P04LogH0_exact q11EdgeS003G021082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04LogDown = N3.frac (737140685993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P04LogUp = N3.frac (368570342997) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082P04LogY = N3.frac (-362370941783) (1836652313769) := rfl
  have hBridge7 : q11EdgeS003G021082P04LogH0 = N3.frac (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284) (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895) := rfl
  have hBridge8 : q11EdgeS003G021082P04LogP6 = N3.frac (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961) (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (737140685993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737140685992 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G021082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1836652313769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1836652313768 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-362370941783 : Int) * 1 < (0 : Int) * 1836652313769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362370941782 rfl
  have hBridge16 : q11EdgeS003G021082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G021082P04LogY) = N3.frac (362370941783) (1836652313769) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-362370941783) (1836652313769))
  have hInt18 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-362370941783 : Int) * (2704720287040457842878346889870129730093116314114391379240570023661565521341313491530509313580247541597963250631458447519284 : Int) * (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) = (-980112037674436798347335201980407892854230155030993659689261674796000092028613155312154654039727173195124411885945667074394023133843372 : Int) * 1836652313769 * 2669252650703640787607803331335625342510542085766313652221244341494631925998626556268485355703365130348551329577849363894895 := rfl
  have hBridge22 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0) = N3.frac (-980112037674436798347335201980407892854230155030993659689261674796000092028613155312154654039727173195124411885945667074394023133843372) (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-980112037674436798347335201980407892854230155030993659689261674796000092028613155312154654039727173195124411885945667074394023133843372 : Int) * (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) = (-1960224075348873596694670403960815785708460310061987319378523349592000184057226310624309308079454346390248823771891334148788046267686744 : Int) * 1 * 4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) = N3.frac (-1960224075348873596694670403960815785708460310061987319378523349592000184057226310624309308079454346390248823771891334148788046267686744) (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2706140577501528155181695301739418172663199986164676076897196672384800265309614426629681370256195669343266543523393878257928541214003504709237559170293018060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (362370941783 : Int) * (5126729179578492830029337946890550108136483837163712406586939200041698697953936729611882129907527351536173299992817766498138834602362276961 : Int) * (2706140577501528155181695301739418172663199986164676076897196672384800265309614426629681370256195669343266543523393878257928541214003504709237559170293018060809 : Int) = (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 1836652313769 * 1473409287764567997955496823154922907641836438418001140618580319861068881215326929967008383426986827031488171237872976002945976562597261016053976161 := rfl
  have hBridge32 : ((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) = N3.frac (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463) (2706140577501528155181695301739418172663199986164676076897196672384800265309614426629681370256195669343266543523393878257928541214003504709237559170293018060809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1836652313769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-362370941783 : Int) * (-362370941783 : Int) * (3373291721673021226985361 : Int) = (131312699448698375219089 : Int) * 1836652313769 * 1836652313769 := rfl
  have hBridge37 : (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) = N3.frac (131312699448698375219089) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G021082P04LogY ^ 2) = (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogY) := pow_two q11EdgeS003G021082P04LogY
  have hBridge39 : (q11EdgeS003G021082P04LogY ^ 2) = N3.frac (131312699448698375219089) (3373291721673021226985361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3373291721673021226985361 - (131312699448698375219089 : Int) * 1) * (3373291721673021226985361 : Int) = (3241979022224322851766272 : Int) * 1 * 3373291721673021226985361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2)) = N3.frac (3241979022224322851766272) (3373291721673021226985361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2706140577501528155181695301739418172663199986164676076897196672384800265309614426629681370256195669343266543523393878257928541214003504709237559170293018060809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3373291721673021226985361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2600798183887510936918969960540313919702387025309136158543536504078606252085154038718380080774655106745638955820944726811711009126995856705338218816013827309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3241979022224322851766272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 3373291721673021226985361 * (2600798183887510936918969960540313919702387025309136158543536504078606252085154038718380080774655106745638955820944726811711009126995856705338218816013827309568 : Int) = (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 2706140577501528155181695301739418172663199986164676076897196672384800265309614426629681370256195669343266543523393878257928541214003504709237559170293018060809 * (3241979022224322851766272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))) = N3.frac (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463) (2600798183887510936918969960540313919702387025309136158543536504078606252085154038718380080774655106745638955820944726811711009126995856705338218816013827309568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2600798183887510936918969960540313919702387025309136158543536504078606252085154038718380080774655106745638955820944726811711009126995856705338218816013827309568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * (1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 : Int) = (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 1 * 2600798183887510936918969960540313919702387025309136158543536504078606252085154038718380080774655106745638955820944726811711009126995856705338218816013827309568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2)))) = N3.frac (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463) (1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G021082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G021082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G021082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G021082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((368570342997 : Int) * 1099511627776 - (737140685993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737140685993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (737140685993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (737140685993 : Int) = (1 : Int) * 1099511627776 * (737140685993 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) / q11EdgeS003G021082P04LogDown) = N3.frac (1) (737140685993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1960224075348873596694670403960815785708460310061987319378523349592000184057226310624309308079454346390248823771891334148788046267686744 : Int) * 1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 - (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255) * (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) = (-28597524092308306098099874082040035832075732811132011469322095177368803972211555467139822314402168862665602283686303632141885622184340031059168230243831927023121 : Int) * 4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 * 1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) = N3.frac (-28597524092308306098099874082040035832075732811132011469322095177368803972211555467139822314402168862665602283686303632141885622184340031059168230243831927023121) (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G021082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28597524092308306098099874082040035832075732811132011469322095177368803972211555467139822314402168862665602283686303632141885622184340031059168230243831927023121 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) * (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Int) = (6728453823841064947537751196490873163334983560191199673563591752026512299257204642229607702213721520572526518260050572637993857083318929270677314181914045657445889283233185983 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogK : Rat) * L2.lo)) = N3.frac (6728453823841064947537751196490873163334983560191199673563591752026512299257204642229607702213721520572526518260050572637993857083318929270677314181914045657445889283233185983) (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1960224075348873596694670403960815785708460310061987319378523349592000184057226310624309308079454346390248823771891334148788046267686744 : Int) * 1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 + (1857777681070245377789444135334708279108370139175172080327470570586470990048692907861852751481778637076994830510296361181825155411544086618909853161463 : Int) * 4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255) * (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) = (-28597523887952761180372882525201180945257822109211296160053166341347041207699746561783602449598366199669952205216872276009285892183572935789318702163748079262191 : Int) * 4902489056948878218472113491017082426420500237097151210789921206102414502578394250486682099329678547074101080906418320208503751477309255 * 1300399091943755468459484980270156959851193512654568079271768252039303126042577019359190040387327553372819477910472363405855504563497928352669109408006913654784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) = N3.frac (-28597523887952761180372882525201180945257822109211296160053166341347041207699746561783602449598366199669952205216872276009285892183572935789318702163748079262191) (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737140685993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28597523887952761180372882525201180945257822109211296160053166341347041207699746561783602449598366199669952205216872276009285892183572935789318702163748079262191 : Int) * 737140685993 + (1 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) * (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) = (-28597523887855734993356004536629010585046740468666368736687722453308136567618010516606313336593150155995570721217187388621217104729561023790242762617263281658351 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 * 737140685993 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) / q11EdgeS003G021082P04LogDown)) = N3.frac (-28597523887855734993356004536629010585046740468666368736687722453308136567618010516606313336593150155995570721217187388621217104729561023790242762617263281658351) (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G021082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28597523887855734993356004536629010585046740468666368736687722453308136567618010516606313336593150155995570721217187388621217104729561023790242762617263281658351 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120) * (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Int) = (6728453843339181546133076041378114369366738596573432339409272371309489393269793091541611059306931948695957005598280922597527420699588133147513096531362575614603367809814069057 : Int) * 71521950056906550765271673914858632791815643196001244359947253862161671932341736064755452221303015435505071285075979987322052750992386059396801017440380251013120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) / q11EdgeS003G021082P04LogDown)) + ((q11EdgeS003G021082P04LogK : Rat) * L2.hi)) = N3.frac (6728453843339181546133076041378114369366738596573432339409272371309489393269793091541611059306931948695957005598280922597527420699588133147513096531362575614603367809814069057) (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1084615156618 : Int) * 6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 ≤ (6728453823841064947537751196490873163334983560191199673563591752026512299257204642229607702213721520572526518260050572637993857083318929270677314181914045657445889283233185983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 845198959314096851919030088260316313716632311135058126359641701306003044993904713276546887158573148943538293708235713395664262951913664658839376637178204447594224350876663808 rfl
  have hInt115 : (6728453823841064947537751196490873163334983560191199673563591752026512299257204642229607702213721520572526518260050572637993857083318929270677314181914045657445889283233185983 : Int) * 1099511627776 < ((1084615156618 : Int)+1) * 6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5975665723542133956841772554071630325517495038337106443490064363124393219305653550955654900914300484966170805591765429804452156934902937990544265315372707552405775649123336191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogK : Rat) * L2.lo))) = N3.frac (1084615156618) 1099511627776 := root129_rdn_cert (1084615156618 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1084615159762 : Int)-1) * 6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 < (6728453843339181546133076041378114369366738596573432339409272371309489393269793091541611059306931948695957005598280922597527420699588133147513096531362575614603367809814069057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273420629970680222181614856868398799569113469265992415175359801673853689698758684598720557807645949170448753057526896859957949526652408930655548894180545180307056768143327231 rfl
  have hInt119 : (6728453843339181546133076041378114369366738596573432339409272371309489393269793091541611059306931948695957005598280922597527420699588133147513096531362575614603367809814069057 : Int) * 1099511627776 ≤ (1084615159762 : Int) * 6820864682856230808760802642331946639234127349472164569849706064430396264299558264232201788072873633909709099300001143200116419886816602649383641952550912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547444052885550586579187785463547839665013880206172154674346262756542574600799579633481230265227684739260346242474246340158470360164193718728093058370366819692943231856672768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) / q11EdgeS003G021082P04LogDown)) + ((q11EdgeS003G021082P04LogK : Rat) * L2.hi))) = N3.frac (1084615159762) 1099511627776 := root129_rup_cert (1084615159762 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G021082P04LogPositive.lo = N3.frac (542307578309) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G021082P04LogPositive.hi = N3.frac (542307579881) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1084615156618 : Int) * 549755813888 = (542307578309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogK : Rat) * L2.lo))) = q11EdgeS003G021082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1084615159762 : Int) * 549755813888 = (542307579881 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G021082P04LogY * q11EdgeS003G021082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G021082P04LogY) * q11EdgeS003G021082P04LogP6) / ((1 : Rat) - (q11EdgeS003G021082P04LogY ^ 2))))) + ((q11EdgeS003G021082P04LogUp - q11EdgeS003G021082P04LogDown) / q11EdgeS003G021082P04LogDown)) + ((q11EdgeS003G021082P04LogK : Rat) * L2.hi))) = q11EdgeS003G021082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G021082P04LogValue : QI := ⟨((542307578309 : Rat) / 549755813888), ((542307579881 : Rat) / 549755813888)⟩
theorem q11EdgeS003G021082P04LogValue_exact : logI q11EdgeS003G021082P04LogArgument = q11EdgeS003G021082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G021082P04LogArgument q11EdgeS003G021082P04LogK q11EdgeS003G021082P04LogPositive q11EdgeS003G021082P04LogValue q11EdgeS003G021082P04LogK_exact q11EdgeS003G021082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04LogArgument = N3.frac (69715786736771303201642842354416195619225241) (25996841448704501507676213099570156025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25996841448704501507676213099570156025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25996841448704501507676213099570156024999999 rfl
  have hInt7 : (0 : Int) * 25996841448704501507676213099570156025000000 < (69715786736771303201642842354416195619225241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69715786736771303201642842354416195619225240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G021082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P04LogPositive.lo = N3.frac (542307578309) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G021082P04LogPositive.hi = N3.frac (542307579881) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G021082P04LogValue.lo = N3.frac (542307578309) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G021082P04LogValue.hi = N3.frac (542307579881) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542307578309 : Int) * 549755813888 = (542307578309 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G021082P04LogPositive.lo = q11EdgeS003G021082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542307579881 : Int) * 549755813888 = (542307579881 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G021082P04LogPositive.hi = q11EdgeS003G021082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G021082P04AtanMagnitude : Rat := ((8193141453568984138171 : Rat) / 1608794535850000000000)
def q11EdgeS003G021082P04AtanReduced : Rat := ((1608794535850000000000 : Rat) / 8193141453568984138171)
def q11EdgeS003G021082P04AtanRatio : Rat := ((-1757963310168984138171 : Rat) / 34381360350125936552684)
def q11EdgeS003G021082P04AtanDown : Rat := ((-56219448011 : Rat) / 1099511627776)
def q11EdgeS003G021082P04AtanUp : Rat := ((-28109724005 : Rat) / 549755813888)
def q11EdgeS003G021082P04AtanIndex : Nat := 1
theorem q11EdgeS003G021082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G021082P04AtanArgument = q11EdgeS003G021082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G021082P04AtanArgument = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (0 : Int) * 1608794535850000000000 ≤ (8193141453568984138171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8193141453568984138171 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G021082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G021082P04AtanMagnitude = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8193141453568984138171 : Int) * 1608794535850000000000 = (8193141453568984138171 : Int) * 1608794535850000000000 := rfl
  have hBridge11 : q11EdgeS003G021082P04AtanArgument = q11EdgeS003G021082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G021082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G021082P04AtanMagnitude = q11EdgeS003G021082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G021082P04AtanMagnitude = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt5 : (1 : Int) * 1608794535850000000000 < (8193141453568984138171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6584346917718984138170 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1608794535850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1608794535850000000000 * (8193141453568984138171 : Int) = (1608794535850000000000 : Int) * 1 * (8193141453568984138171 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G021082P04AtanMagnitude) = N3.frac (1608794535850000000000) (8193141453568984138171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G021082P04AtanReduced = N3.frac (1608794535850000000000) (8193141453568984138171) := rfl
  have hInt14 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1608794535850000000000 : Int) * 8193141453568984138171 = (1608794535850000000000 : Int) * 8193141453568984138171 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G021082P04AtanMagnitude) = q11EdgeS003G021082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G021082P04AtanIndex_exact : atIdx q11EdgeS003G021082P04AtanReduced = q11EdgeS003G021082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G021082P04AtanReduced = N3.frac (1608794535850000000000) (8193141453568984138171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8193141453568984138171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8193141453568984138170 rfl
  have hInt12 : (1 : Int) * 8193141453568984138171 ≤ (1608794535850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4677214833231015861829 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G021082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8193141453568984138171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8193141453568984138170 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1608794535850000000000 : Int) * 8 < (3 : Int) * 8193141453568984138171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11709068073906952414512 rfl
  have hBridge25 : q11EdgeS003G021082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G021082P04AtanIndex]
theorem q11EdgeS003G021082P04AtanRatio_exact : (q11EdgeS003G021082P04AtanReduced - (q11EdgeS003G021082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G021082P04AtanReduced * ((q11EdgeS003G021082P04AtanIndex : Rat) / 4)) = q11EdgeS003G021082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G021082P04AtanReduced = N3.frac (1608794535850000000000) (8193141453568984138171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G021082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G021082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G021082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32772565814275936552684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1608794535850000000000 : Int) * 4 - (1 : Int) * 8193141453568984138171) * (32772565814275936552684 : Int) = (-1757963310168984138171 : Int) * 8193141453568984138171 * 4 := rfl
  have hBridge16 : (q11EdgeS003G021082P04AtanReduced - ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1757963310168984138171) (32772565814275936552684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1608794535850000000000 : Int) * (1 : Int) * (8193141453568984138171 : Int) = (402198633962500000000 : Int) * 8193141453568984138171 * 4 := rfl
  have hBridge22 : (q11EdgeS003G021082P04AtanReduced * ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (402198633962500000000) (8193141453568984138171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8193141453568984138171 + (402198633962500000000 : Int) * 1) * (8193141453568984138171 : Int) = (8595340087531484138171 : Int) * 1 * 8193141453568984138171 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G021082P04AtanReduced * ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8595340087531484138171) (8193141453568984138171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32772565814275936552684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8193141453568984138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34381360350125936552684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8595340087531484138171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1757963310168984138171 : Int) * 8193141453568984138171 * (34381360350125936552684 : Int) = (-1757963310168984138171 : Int) * 32772565814275936552684 * (8595340087531484138171 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G021082P04AtanReduced - ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P04AtanReduced * ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1757963310168984138171) (34381360350125936552684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G021082P04AtanRatio = N3.frac (-1757963310168984138171) (34381360350125936552684) := rfl
  have hInt35 : (34381360350125936552684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34381360350125936552684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1757963310168984138171 : Int) * 34381360350125936552684 = (-1757963310168984138171 : Int) * 34381360350125936552684 := rfl
  have hBridge38 : ((q11EdgeS003G021082P04AtanReduced - ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G021082P04AtanReduced * ((q11EdgeS003G021082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G021082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G021082P04AtanDown_exact : rdn q11EdgeS003G021082P04AtanRatio = q11EdgeS003G021082P04AtanDown := by
  have hBridge1 : q11EdgeS003G021082P04AtanRatio = N3.frac (-1757963310168984138171) (34381360350125936552684) := rfl
  have hInt2 : 0 < (34381360350125936552684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-56219448011 : Int) * 34381360350125936552684 ≤ (-1757963310168984138171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16976923937581995073828 rfl
  have hInt4 : (-1757963310168984138171 : Int) * 1099511627776 < ((-56219448011 : Int)+1) * 34381360350125936552684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17404436412543941478855 rfl
  have hBridge5 : (rdn q11EdgeS003G021082P04AtanRatio) = N3.frac (-56219448011) 1099511627776 := root129_rdn_cert (-56219448011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56219448011 : Int) * 1099511627776 = (-56219448011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G021082P04AtanRatio) = q11EdgeS003G021082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G021082P04AtanUp_exact : rup q11EdgeS003G021082P04AtanRatio = q11EdgeS003G021082P04AtanUp := by
  have hBridge1 : q11EdgeS003G021082P04AtanRatio = N3.frac (-1757963310168984138171) (34381360350125936552684) := rfl
  have hInt2 : 0 < (34381360350125936552684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-56219448010 : Int)-1) * 34381360350125936552684 < (-1757963310168984138171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16976923937581995073827 rfl
  have hInt4 : (-1757963310168984138171 : Int) * 1099511627776 ≤ (-56219448010 : Int) * 34381360350125936552684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17404436412543941478856 rfl
  have hBridge5 : (rup q11EdgeS003G021082P04AtanRatio) = N3.frac (-56219448010) 1099511627776 := root129_rup_cert (-56219448010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G021082P04AtanUp = N3.frac (-28109724005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-56219448010 : Int) * 549755813888 = (-28109724005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G021082P04AtanRatio) = q11EdgeS003G021082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G021082P04AtanH0 : Rat := ((8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G021082P04AtanH1 : Rat := ((2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G021082P04AtanH2 : Rat := ((1222143121471811870604365949380777263226271699608087756597564165966914279693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G021082P04AtanH3 : Rat := ((144395077303741789259028600141384140389806045299215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G021082P04AtanH4 : Rat := ((13269738378748967135062847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G021082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G021082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G021082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G021082P04AtanP1 : Rat := ((3160626334661531856121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G021082P04AtanP2 : Rat := ((9989558827355989566909487777490895445166641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G021082P04AtanP3 : Rat := ((31573262701391911610694110033013200960283253670943526598880859561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G021082P04AtanP4 : Rat := ((99791285565205973370007890047113977688006771069338041198104657773379468640728259222881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G021082P04AtanP5 : Rat := ((315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G021082P04AtanP6 : Rat := ((996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G021082P04AtanH6_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 6 0 = q11EdgeS003G021082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G021082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G021082P04AtanH5_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 5 1 = q11EdgeS003G021082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3160626334661531856121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH6)) = q11EdgeS003G021082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 5 0 q11EdgeS003G021082P04AtanH6 q11EdgeS003G021082P04AtanH5 q11EdgeS003G021082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c6753572a77af86c : q11EdgeS003G021082P04AtanH4 = N3.frac (13269738378748967135062847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanH4_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 4 2 = q11EdgeS003G021082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH4 = N3.frac (13269738378748967135062847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6753572a77af86c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3160626334661531856121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3160626334661531856121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH5) = N3.frac (-3160626334661531856121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3160626334661531856121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269738378748967135062847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH5)) = N3.frac (13269738378748967135062847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269738378748967135062847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269738378748967135062847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH5)) = q11EdgeS003G021082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 4 1 q11EdgeS003G021082P04AtanH5 q11EdgeS003G021082P04AtanH4 q11EdgeS003G021082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa4e6bbaab8ad1dd : q11EdgeS003G021082P04AtanH3 = N3.frac (144395077303741789259028600141384140389806045299215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanH3_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 3 3 = q11EdgeS003G021082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH3 = N3.frac (144395077303741789259028600141384140389806045299215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa4e6bbaab8ad1dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH4 = N3.frac (13269738378748967135062847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6753572a77af86c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3160626334661531856121 : Int) * (13269738378748967135062847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41940684573942806162314042503982650875896636487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH4) = N3.frac (-41940684573942806162314042503982650875896636487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41940684573942806162314042503982650875896636487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144395077303741789259028600141384140389806045299215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH4)) = N3.frac (144395077303741789259028600141384140389806045299215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144395077303741789259028600141384140389806045299215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144395077303741789259028600141384140389806045299215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH4)) = q11EdgeS003G021082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 3 2 q11EdgeS003G021082P04AtanH4 q11EdgeS003G021082P04AtanH3 q11EdgeS003G021082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e91b86a21d92c352 : q11EdgeS003G021082P04AtanH2 = N3.frac (1222143121471811870604365949380777263226271699608087756597564165966914279693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanH2_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 2 4 = q11EdgeS003G021082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH2 = N3.frac (1222143121471811870604365949380777263226271699608087756597564165966914279693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e91b86a21d92c352
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH3 = N3.frac (144395077303741789259028600141384140389806045299215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa4e6bbaab8ad1dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3160626334661531856121 : Int) * (144395077303741789259028600141384140389806045299215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-456378883921693959371843726813053648434928185343236276141786305774245015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH3) = N3.frac (-456378883921693959371843726813053648434928185343236276141786305774245015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-456378883921693959371843726813053648434928185343236276141786305774245015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222143121471811870604365949380777263226271699608087756597564165966914279693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH3)) = N3.frac (1222143121471811870604365949380777263226271699608087756597564165966914279693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222143121471811870604365949380777263226271699608087756597564165966914279693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222143121471811870604365949380777263226271699608087756597564165966914279693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH3)) = q11EdgeS003G021082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 2 3 q11EdgeS003G021082P04AtanH3 q11EdgeS003G021082P04AtanH2 q11EdgeS003G021082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9231ad4078553243 : q11EdgeS003G021082P04AtanH1 = N3.frac (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanH1_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 1 5 = q11EdgeS003G021082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH1 = N3.frac (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9231ad4078553243
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH2 = N3.frac (1222143121471811870604365949380777263226271699608087756597564165966914279693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e91b86a21d92c352
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3160626334661531856121 : Int) * (1222143121471811870604365949380777263226271699608087756597564165966914279693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3862737734449256044518719991127622896081600047960009757137635185095217331457827337582210028050853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH2) = N3.frac (-3862737734449256044518719991127622896081600047960009757137635185095217331457827337582210028050853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3862737734449256044518719991127622896081600047960009757137635185095217331457827337582210028050853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH2)) = N3.frac (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH2)) = q11EdgeS003G021082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 1 4 q11EdgeS003G021082P04AtanH2 q11EdgeS003G021082P04AtanH1 q11EdgeS003G021082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8d148abaf84b988d : q11EdgeS003G021082P04AtanH0 = N3.frac (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanH0_exact : hsum (-q11EdgeS003G021082P04AtanDown ^ 2) 0 6 = q11EdgeS003G021082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge8 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (-3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G021082P04AtanH0 = N3.frac (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d148abaf84b988d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G021082P04AtanH1 = N3.frac (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9231ad4078553243
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3160626334661531856121 : Int) * (2463202288754201889121731350634705069470042123273973939531695421849568565945182007938939000383694427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7785262021435089325991754818938100035792807274954921545727088051595170485991141046987580113081360784740462323476593537667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH1) = N3.frac (-7785262021435089325991754818938100035792807274954921545727088051595170485991141046987580113081360784740462323476593537667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7785262021435089325991754818938100035792807274954921545727088051595170485991141046987580113081360784740462323476593537667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH1)) = N3.frac (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G021082P04AtanDown ^ 2)) * q11EdgeS003G021082P04AtanH1)) = q11EdgeS003G021082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G021082P04AtanDown ^ 2) 0 5 q11EdgeS003G021082P04AtanH1 q11EdgeS003G021082P04AtanH0 q11EdgeS003G021082P04AtanH1_exact hBridge33
theorem q11EdgeS003G021082P04AtanP0_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G021082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G021082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_59f4b8c3c8c80a35 : q11EdgeS003G021082P04AtanP1 = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP1_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G021082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP1 = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59f4b8c3c8c80a35
  have hBridge2 : q11EdgeS003G021082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP0 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3160626334661531856121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3160626334661531856121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP0 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 0 q11EdgeS003G021082P04AtanP0 q11EdgeS003G021082P04AtanP1 q11EdgeS003G021082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f90f0447d6a0ab07 : q11EdgeS003G021082P04AtanP2 = N3.frac (9989558827355989566909487777490895445166641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP2_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G021082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP2 = N3.frac (9989558827355989566909487777490895445166641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f90f0447d6a0ab07
  have hBridge2 : q11EdgeS003G021082P04AtanP1 = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59f4b8c3c8c80a35
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3160626334661531856121 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9989558827355989566909487777490895445166641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP1 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (9989558827355989566909487777490895445166641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9989558827355989566909487777490895445166641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9989558827355989566909487777490895445166641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP1 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 1 q11EdgeS003G021082P04AtanP1 q11EdgeS003G021082P04AtanP2 q11EdgeS003G021082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b48d6d40c7b006e5 : q11EdgeS003G021082P04AtanP3 = N3.frac (31573262701391911610694110033013200960283253670943526598880859561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP3_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G021082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP3 = N3.frac (31573262701391911610694110033013200960283253670943526598880859561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b48d6d40c7b006e5
  have hBridge2 : q11EdgeS003G021082P04AtanP2 = N3.frac (9989558827355989566909487777490895445166641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f90f0447d6a0ab07
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9989558827355989566909487777490895445166641 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31573262701391911610694110033013200960283253670943526598880859561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP2 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (31573262701391911610694110033013200960283253670943526598880859561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31573262701391911610694110033013200960283253670943526598880859561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31573262701391911610694110033013200960283253670943526598880859561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP2 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 2 q11EdgeS003G021082P04AtanP2 q11EdgeS003G021082P04AtanP3 q11EdgeS003G021082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4356930c7f46c5eb : q11EdgeS003G021082P04AtanP4 = N3.frac (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP4_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G021082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP4 = N3.frac (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4356930c7f46c5eb
  have hBridge2 : q11EdgeS003G021082P04AtanP3 = N3.frac (31573262701391911610694110033013200960283253670943526598880859561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b48d6d40c7b006e5
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31573262701391911610694110033013200960283253670943526598880859561 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP3 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP3 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 3 q11EdgeS003G021082P04AtanP3 q11EdgeS003G021082P04AtanP4 q11EdgeS003G021082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56e15ceb247cfcf2 : q11EdgeS003G021082P04AtanP5 = N3.frac (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP5_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G021082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP5 = N3.frac (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56e15ceb247cfcf2
  have hBridge2 : q11EdgeS003G021082P04AtanP4 = N3.frac (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4356930c7f46c5eb
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99791285565205973370007890047113977688006771069338041198104657773379468640728259222881 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP4 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP4 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 4 q11EdgeS003G021082P04AtanP4 q11EdgeS003G021082P04AtanP5 q11EdgeS003G021082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90d358bbd42de7fc : q11EdgeS003G021082P04AtanP6 = N3.frac (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanP6_exact : (q11EdgeS003G021082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G021082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G021082P04AtanP6 = N3.frac (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90d358bbd42de7fc
  have hBridge2 : q11EdgeS003G021082P04AtanP5 = N3.frac (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_56e15ceb247cfcf2
  have hBridge3 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56219448011 : Int) * (-56219448011 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3160626334661531856121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G021082P04AtanDown ^ 2) = (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanDown) := pow_two q11EdgeS003G021082P04AtanDown
  have hBridge10 : (q11EdgeS003G021082P04AtanDown ^ 2) = N3.frac (3160626334661531856121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315402965127119187932001125209822755595484828411249652465021610631177493684852131910589742169143704963104601 : Int) * (3160626334661531856121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G021082P04AtanP5 * (q11EdgeS003G021082P04AtanDown ^ 2)) = N3.frac (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G021082P04AtanP5 * (q11EdgeS003G021082P04AtanDown ^ 2)) = q11EdgeS003G021082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G021082P04AtanDown ^ 2) 5 q11EdgeS003G021082P04AtanP5 q11EdgeS003G021082P04AtanP6 q11EdgeS003G021082P04AtanP5_exact hBridge19
def q11EdgeS003G021082P04AtanSeries : QI := ⟨((-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979 : Rat) / (45045 * 2 ^ 520)), ((-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G021082P04AtanShifted : QI := ⟨((2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G021082P04AtanPositive : QI := ⟨((20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G021082P04AtanValue : QI := ⟨((1513922468693 : Rat) / 1099511627776), ((1513922468695 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_597f65c6ad92e04e : q11EdgeS003G021082P04AtanSeries.lo = N3.frac (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8eaba60bca7541e : q11EdgeS003G021082P04AtanSeries.hi = N3.frac (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanSeries_exact : atser q11EdgeS003G021082P04AtanRatio = q11EdgeS003G021082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G021082P04AtanRatio q11EdgeS003G021082P04AtanDown q11EdgeS003G021082P04AtanUp q11EdgeS003G021082P04AtanH0 q11EdgeS003G021082P04AtanP6 q11EdgeS003G021082P04AtanSeries
    q11EdgeS003G021082P04AtanDown_exact q11EdgeS003G021082P04AtanUp_exact q11EdgeS003G021082P04AtanH0_exact q11EdgeS003G021082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04AtanDown = N3.frac (-56219448011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G021082P04AtanUp = N3.frac (-28109724005) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G021082P04AtanH0 = N3.frac (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d148abaf84b988d
  have hBridge7 : q11EdgeS003G021082P04AtanP6 = N3.frac (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_90d358bbd42de7fc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-56219448011 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56219448010 rfl
  have hBridge11 : q11EdgeS003G021082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56219448011 : Int) * (8939710565549703173831768176171498044516637764878304550412507582361748839802363598344733569002596225140664028562093471010173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-502585593373308945217716786640477823333691280447095084413740698630729639494308547832060634538187939603320412515764432978778956625615903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) = N3.frac (-502585593373308945217716786640477823333691280447095084413740698630729639494308547832060634538187939603320412515764432978778956625615903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G021082P04AtanDown) = N3.frac (56219448011) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56219448011) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56219448011 : Int) * (996870917611105671881187948762048004701449773264571050615084494552295877077682138761792659214302242289611360194588120522205112721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) = N3.frac (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat)) = N3.frac (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-502585593373308945217716786640477823333691280447095084413740698630729639494308547832060634538187939603320412515764432978778956625615903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) - (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat))) = N3.frac (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-502585593373308945217716786640477823333691280447095084413740698630729639494308547832060634538187939603320412515764432978778956625615903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56043532726315419636551670454347689610199439104375289928270392313855010782058397608501890317859905018041531469854641685256312505696654247931 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7898653105139319157360024548324676177652609772850774595658777708852763498802201356005321208646246098905899171876199440745159297453063465678853805051758783839149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) + (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat))) = N3.frac (-7898653105139319157360024548324676177652609772850774595658777708852763498802201356005321208646246098905899171876199440745159297453063465678853805051758783839149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28109724005 : Int) * 1099511627776 - (-56219448011 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G021082P04AtanUp - q11EdgeS003G021082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7898653105139319157360024548324676177652609772850774595658777708852763498802201356005321208646246098905899171876199440745159297453063465678853805051758783839149 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) + (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P04AtanUp - q11EdgeS003G021082P04AtanDown)) = N3.frac (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G021082P04AtanSeries.lo = N3.frac (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597f65c6ad92e04e
  have hBridge53 : q11EdgeS003G021082P04AtanSeries.hi = N3.frac (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8eaba60bca7541e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) - (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat))) = q11EdgeS003G021082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G021082P04AtanDown * q11EdgeS003G021082P04AtanH0) + (((-q11EdgeS003G021082P04AtanDown) * q11EdgeS003G021082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G021082P04AtanUp - q11EdgeS003G021082P04AtanDown)) = q11EdgeS003G021082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3140e54839f072b9 : q11EdgeS003G021082P04AtanShifted.lo = N3.frac (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e94b8097eea53c6 : q11EdgeS003G021082P04AtanShifted.hi = N3.frac (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanShifted_exact : atanS q11EdgeS003G021082P04AtanReduced = q11EdgeS003G021082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G021082P04AtanReduced q11EdgeS003G021082P04AtanRatio q11EdgeS003G021082P04AtanIndex q11EdgeS003G021082P04AtanSeries q11EdgeS003G021082P04AtanShifted
    q11EdgeS003G021082P04AtanIndex_exact q11EdgeS003G021082P04AtanRatio_exact q11EdgeS003G021082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G021082P04AtanSeries.lo = N3.frac (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597f65c6ad92e04e
  have hBridge9 : q11EdgeS003G021082P04AtanSeries.hi = N3.frac (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8eaba60bca7541e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7898653105139319545741706341690534258955686021480263594340890702173522701716020091020545928310941525823999074645341215772972383545730344505099469529572722000979 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G021082P04AtanSeries.lo) = N3.frac (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7898653104998699993911040678262092130436576596608328992322434083362312773555876486030184866287926910493404176035305036632795536124738011614380264240136942861229 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G021082P04AtanSeries.hi) = N3.frac (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G021082P04AtanShifted.lo = N3.frac (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3140e54839f072b9
  have hBridge21 : q11EdgeS003G021082P04AtanShifted.hi = N3.frac (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e94b8097eea53c6
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G021082P04AtanSeries.lo) = q11EdgeS003G021082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G021082P04AtanSeries.hi) = q11EdgeS003G021082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G021082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d84ededf61b7ea6b : q11EdgeS003G021082P04AtanPositive.lo = N3.frac (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ef3a7ab0a329539 : q11EdgeS003G021082P04AtanPositive.hi = N3.frac (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G021082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G021082P04AtanPositive_exact : atanP q11EdgeS003G021082P04AtanMagnitude = q11EdgeS003G021082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G021082P04AtanMagnitude q11EdgeS003G021082P04AtanReduced q11EdgeS003G021082P04AtanShifted q11EdgeS003G021082P04AtanPositive
    q11EdgeS003G021082P04AtanReduced_exact q11EdgeS003G021082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04AtanMagnitude = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (1 : Int) * 1608794535850000000000 < (8193141453568984138171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6584346917718984138170 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G021082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G021082P04AtanShifted.lo = N3.frac (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3140e54839f072b9
  have hBridge24 : q11EdgeS003G021082P04AtanShifted.hi = N3.frac (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e94b8097eea53c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2858933186368526053058411549876594742932593066895654813775326060523150345447743266010958624428570270924776524729401493142644901857798118207553213959198787767313779717303629283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P04AtanShifted.hi) = N3.frac (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2858933186355115527532375242157457032062759202076456590709915605591303238483029481649179043862243935761807355339330444447163681634598122390273268086044813676710199518598597149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P04AtanShifted.lo) = N3.frac (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G021082P04AtanPositive.lo = N3.frac (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d84ededf61b7ea6b
  have hBridge46 : q11EdgeS003G021082P04AtanPositive.hi = N3.frac (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef3a7ab0a329539
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G021082P04AtanShifted.hi) = q11EdgeS003G021082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G021082P04AtanShifted.lo) = q11EdgeS003G021082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G021082P04AtanValue_exact : atanI q11EdgeS003G021082P04AtanArgument = q11EdgeS003G021082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G021082P04AtanArgument q11EdgeS003G021082P04AtanMagnitude q11EdgeS003G021082P04AtanPositive q11EdgeS003G021082P04AtanValue
    q11EdgeS003G021082P04AtanMagnitude_exact q11EdgeS003G021082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04AtanArgument = N3.frac (8193141453568984138171) (1608794535850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1608794535850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1608794535849999999999 rfl
  have hInt7 : (0 : Int) * 1608794535850000000000 ≤ (8193141453568984138171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8193141453568984138171 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G021082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G021082P04AtanPositive.lo = N3.frac (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d84ededf61b7ea6b
  have hBridge10 : q11EdgeS003G021082P04AtanPositive.hi = N3.frac (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ef3a7ab0a329539
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1513922468693 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10084324719324965528735146524152645671911748312773380554204161626970922101625070702960006106146719306587795483322594587486351822740248414918536239454910480072957197164899991552 rfl
  have hInt13 : (20302439792091970876914557077988803713996839747036271744112456266149466808736958386597647323271317080561900301268451601267584313601933977199550558019416156376171140014842382877 : Int) * 1099511627776 < ((1513922468693 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4660663273943205524739266465207274709248115783627604790023324340618112584279785829511684024735315969298373585329999752374667309370692338090182113071433711927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G021082P04AtanPositive.lo) = N3.frac (1513922468693) 1099511627776 := root129_rdn_cert (1513922468693 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1513922468695 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10084365557582002594885984265870489684283683527342795711224509275720140960605623607627189130125936786301223722257192998669469619613138955370413850167993485213317128443444330495 rfl
  have hInt17 : (20302439792105381402514318325674282280134045676802269569083666041563318842422809600797372077267167698387227921312932826342496379168396944716135599553124834231818311976179135971 : Int) * 1099511627776 ≤ (1513922468695 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4660622435686168458588428723489430696876180569058189633002976691868893725299232924844501000756098489584945346395401341191549512497801797638304502358350706786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G021082P04AtanPositive.hi) = N3.frac (1513922468695) 1099511627776 := root129_rup_cert (1513922468695 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G021082P04AtanValue.lo = N3.frac (1513922468693) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G021082P04AtanValue.hi = N3.frac (1513922468695) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1513922468693 : Int) * 1099511627776 = (1513922468693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G021082P04AtanPositive.lo) = q11EdgeS003G021082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1513922468695 : Int) * 1099511627776 = (1513922468695 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G021082P04AtanPositive.hi) = q11EdgeS003G021082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G021082P04 : EV := ⟨⟨((-417686334621 : Rat) / 1099511627776), ((-417686332093 : Rat) / 1099511627776)⟩, ⟨((542307578309 : Rat) / 1099511627776), ((542307579881 : Rat) / 1099511627776)⟩, ⟨((1513922468693 : Rat) / 1099511627776), ((1513922468695 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G021082P04AtU_exact : edge q11EdgeS003G021082P04U q11EdgeS003G021082Y = q11EdgeS003G021082P04 := by
  refine q11Edge082_exact q11EdgeS003G021082P04U q11EdgeS003G021082Y q11EdgeS003G021082P04LogArgument q11EdgeS003G021082P04AtanArgument q11EdgeS003G021082P04LogValue q11EdgeS003G021082P04AtanValue q11EdgeS003G021082P04
    q11EdgeS003G021082P04LogArgument_exact q11EdgeS003G021082P04AtanArgument_exact q11EdgeS003G021082P04LogValue_exact q11EdgeS003G021082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G021082P04U = N3.frac (8193141453568984138171) (5098709782749406645000) := rfl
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
  have hInt18 : (0 : Int) * 5098709782749406645000 ≤ (8193141453568984138171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8193141453568984138171 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G021082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1019741956549881329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019741956549881328 rfl
  have hInt22 : (0 : Int) * 1019741956549881329 ≤ (321758907170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321758907170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G021082P04LogValue.lo = N3.frac (542307578309) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G021082P04LogValue.hi = N3.frac (542307579881) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542307578309 : Int) * (1099511627776 : Int) = (542307578309 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) = N3.frac (542307578309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542307579881 : Int) * (1099511627776 : Int) = (542307579881 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) = N3.frac (542307579881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G021082P04AtanValue.lo = N3.frac (1513922468693) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G021082P04AtanValue.hi = N3.frac (1513922468695) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542307578309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-557204049467 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) - (1 : Rat)) = N3.frac (-557204049467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8193141453568984138171 : Int) * (-557204049467 : Int) * (5606090692788215424942100971520000 : Int) = (-4565251595784580521422372246904857 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4565251595784580521422372246904857) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (321758907170000000 : Int) * (1513922468693 : Int) * (8759516707481586601472032768 : Int) = (3805609680209126704912578125 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.lo) = N3.frac (3805609680209126704912578125) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5606090692788215424942100971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4565251595784580521422372246904857 : Int) * 8759516707481586601472032768 + (3805609680209126704912578125 : Int) * 5606090692788215424942100971520000) * (5606090692788215424942100971520000 : Int) = (-2129661400450739430278322246904857 : Int) * 5606090692788215424942100971520000 * 8759516707481586601472032768 := rfl
  have hBridge57 : ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.lo)) = N3.frac (-2129661400450739430278322246904857) (5606090692788215424942100971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542307579881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-557204047895 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) - (1 : Rat)) = N3.frac (-557204047895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5098709782749406645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8193141453568984138171 : Int) * (-557204047895 : Int) * (1121218138557643084988420194304000 : Int) = (-913050316580992431282385836340009 : Int) * 5098709782749406645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) - (1 : Rat))) = N3.frac (-913050316580992431282385836340009) (1121218138557643084988420194304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1019741956549881329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (321758907170000000 : Int) * (1513922468695 : Int) * (8759516707481586601472032768 : Int) = (3805609680214154187837109375 : Int) * 1019741956549881329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.hi) = N3.frac (3805609680214154187837109375) (8759516707481586601472032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8759516707481586601472032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1121218138557643084988420194304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-913050316580992431282385836340009 : Int) * 8759516707481586601472032768 + (3805609680214154187837109375 : Int) * 1121218138557643084988420194304000) * (1121218138557643084988420194304000 : Int) = (-425932277513580695239235836340009 : Int) * 1121218138557643084988420194304000 * 8759516707481586601472032768 := rfl
  have hBridge77 : ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.hi)) = N3.frac (-425932277513580695239235836340009) (1121218138557643084988420194304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5606090692788215424942100971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-417686334621 : Int) * 5606090692788215424942100971520000 ≤ (-2129661400450739430278322246904857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2303968379655141520438813123411968 rfl
  have hInt80 : (-2129661400450739430278322246904857 : Int) * 1099511627776 < ((-417686334621 : Int)+1) * 5606090692788215424942100971520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3302122313133073904503287848108031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.lo))) = N3.frac (-417686334621) 1099511627776 := root129_rdn_cert (-417686334621 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1121218138557643084988420194304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-417686332093 : Int)-1) * 1121218138557643084988420194304000 < (-425932277513580695239235836340009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108143589573975265920521408086015 rfl
  have hInt84 : (-425932277513580695239235836340009 : Int) * 1099511627776 ≤ (-417686332093 : Int) * 1121218138557643084988420194304000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1013074548983667819067898786217984 rfl
  have hBridge85 : (rup ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.hi))) = N3.frac (-417686332093) 1099511627776 := root129_rup_cert (-417686332093 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G021082P04.g.lo = N3.frac (-417686334621) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-417686334621 : Int) * 1099511627776 = (-417686334621 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.lo))) = q11EdgeS003G021082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G021082P04.g.hi = N3.frac (-417686332093) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-417686332093 : Int) * 1099511627776 = (-417686332093 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G021082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G021082Y * q11EdgeS003G021082P04AtanValue.hi))) = q11EdgeS003G021082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G021082P04.l.lo = N3.frac (542307578309) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542307578309 : Int) * 1099511627776 = (542307578309 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.lo) = q11EdgeS003G021082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G021082P04.l.hi = N3.frac (542307579881) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542307579881 : Int) * 1099511627776 = (542307579881 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G021082P04LogValue.hi) = q11EdgeS003G021082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G021082P04.a.lo = N3.frac (1513922468693) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1513922468693 : Int) * 1099511627776 = (1513922468693 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G021082P04AtanValue.lo = q11EdgeS003G021082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G021082P04.a.hi = N3.frac (1513922468695) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1513922468695 : Int) * 1099511627776 = (1513922468695 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G021082P04AtanValue.hi = q11EdgeS003G021082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G021082P04_exact : edge (q11EdgeS003G021082X - pinnedEdge 4) q11EdgeS003G021082Y = q11EdgeS003G021082P04 := by
  rw [q11EdgeS003G021082P04U_exact]
  exact q11EdgeS003G021082P04AtU_exact

end Li2Lean.P0.Q11Data
end
