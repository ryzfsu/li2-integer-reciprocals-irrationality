/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G019.Coordinates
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
def q11EdgeS000G019082P03U : Rat := ((139158325675740527919 : Rat) / 78142478488466811250)
def q11EdgeS000G019082P03LogArgument : Rat := ((19372200459669903337220078047248818470561 : Rat) / 6106246944320498342266380692743126562500)
def q11EdgeS000G019082P03AtanArgument : Rat := ((139158325675740527919 : Rat) / 2675977353125000000)
theorem q11EdgeS000G019082P03U_exact : q11EdgeS000G019082X - pinnedEdge 3 = q11EdgeS000G019082P03U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 32 - (20 : Int) * 312569913953867245000) * (78142478488466811250 : Int) = (139158325675740527919 : Int) * 312569913953867245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G019082X - pinnedEdge 3) = N3.frac (139158325675740527919) (78142478488466811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082P03U = N3.frac (139158325675740527919) (78142478488466811250) := rfl
  have hInt9 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139158325675740527919 : Int) * 78142478488466811250 = (139158325675740527919 : Int) * 78142478488466811250 := rfl
  have hBridge12 : (q11EdgeS000G019082X - pinnedEdge 3) = q11EdgeS000G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082P03LogArgument_exact : q11EdgeS000G019082P03U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082P03LogArgument := by
  have hBridge1 : q11EdgeS000G019082P03U = N3.frac (139158325675740527919) (78142478488466811250) := rfl
  have hInt2 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139158325675740527919 : Int) * (139158325675740527919 : Int) * (6106246944320498342266380692743126562500 : Int) = (19365039604875465456272812422248818470561 : Int) * 78142478488466811250 * 78142478488466811250 := rfl
  have hBridge6 : (q11EdgeS000G019082P03U * q11EdgeS000G019082P03U) = N3.frac (19365039604875465456272812422248818470561) (6106246944320498342266380692743126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03U ^ 2) = (q11EdgeS000G019082P03U * q11EdgeS000G019082P03U) := pow_two q11EdgeS000G019082P03U
  have hBridge8 : (q11EdgeS000G019082P03U ^ 2) = N3.frac (19365039604875465456272812422248818470561) (6106246944320498342266380692743126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19365039604875465456272812422248818470561 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 6106246944320498342266380692743126562500) * (6106246944320498342266380692743126562500 : Int) = (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082P03U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082P03LogArgument = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := rfl
  have hInt23 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 = (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 := rfl
  have hBridge26 : ((q11EdgeS000G019082P03U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082P03AtanArgument_exact : q11EdgeS000G019082P03U / q11EdgeS000G019082Y = q11EdgeS000G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G019082P03U = N3.frac (139158325675740527919) (78142478488466811250) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139158325675740527919 : Int) * 62513982790773449 * (2675977353125000000 : Int) = (139158325675740527919 : Int) * 78142478488466811250 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082P03U / q11EdgeS000G019082Y) = N3.frac (139158325675740527919) (2675977353125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082P03AtanArgument = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hInt10 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139158325675740527919 : Int) * 2675977353125000000 = (139158325675740527919 : Int) * 2675977353125000000 := rfl
  have hBridge13 : (q11EdgeS000G019082P03U / q11EdgeS000G019082Y) = q11EdgeS000G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082P03LogK : Int := 2
def q11EdgeS000G019082P03LogDown : Rat := ((872056103169 : Rat) / 1099511627776)
def q11EdgeS000G019082P03LogUp : Rat := ((436028051585 : Rat) / 549755813888)
def q11EdgeS000G019082P03LogY : Rat := ((-227455524607 : Rat) / 1971567730945)
theorem q11EdgeS000G019082P03LogK_exact : logRed q11EdgeS000G019082P03LogArgument = q11EdgeS000G019082P03LogK := by
  have hBridge1 : q11EdgeS000G019082P03LogArgument = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := rfl
  have hInt2 : (6106246944320498342266380692743126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2565289759442027848054469023790149387959 : Int) * 19372200459669903337220078047248818470561 + (8138437228332472757662307419398764511910 : Int) * 6106246944320498342266380692743126562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082P03LogArgument.num = (19372200459669903337220078047248818470561 : Int) ∧ q11EdgeS000G019082P03LogArgument.den = (6106246944320498342266380692743126562500 : Nat) := N3.canonical hInt2 (-2565289759442027848054469023790149387959) (8138437228332472757662307419398764511910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19372200459669903337220078047248818470561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19372200459669903337220078047248818470561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19372200459669903337220078047248818470561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6106246944320498342266380692743126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6106246944320498342266380692743126562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6106246944320498342266380692743126562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12212493888640996684532761385486253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19372200459669903337220078047248818470561 : Int) * 1 * (12212493888640996684532761385486253125000 : Int) = (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G019082P03LogArgument / pow2z (1 : Int)) = N3.frac (19372200459669903337220078047248818470561) (12212493888640996684532761385486253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12212493888640996684532761385486253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12212493888640996684532761385486253124999 rfl
  have hInt41 : (4 : Int) * 12212493888640996684532761385486253125000 < (19372200459669903337220078047248818470561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9266625824445723273529188599801442911682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G019082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19372200459669903337220078047248818470561 : Int) - (Nat.log2 6106246944320498342266380692743126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G019082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G019082P03LogDown_exact : rdn (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK) = q11EdgeS000G019082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogArgument = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := rfl
  have hInt10 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19372200459669903337220078047248818470561 : Int) * 1 * (24424987777281993369065522770972506250000 : Int) = (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK) = N3.frac (19372200459669903337220078047248818470561) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24424987777281993369065522770972506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872056103169 : Int) * 24424987777281993369065522770972506250000 ≤ (19372200459669903337220078047248818470561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7640854083645241796193166246762539652336 rfl
  have hInt18 : (19372200459669903337220078047248818470561 : Int) * 1099511627776 < ((872056103169 : Int)+1) * 24424987777281993369065522770972506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16784133693636751572872356524209966597663 rfl
  have hBridge19 : (rdn (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK)) = N3.frac (872056103169) 1099511627776 := root129_rdn_cert (872056103169 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P03LogDown = N3.frac (872056103169) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872056103169 : Int) * 1099511627776 = (872056103169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK)) = q11EdgeS000G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P03LogUp_exact : rup (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK) = q11EdgeS000G019082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogArgument = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := rfl
  have hInt10 : (6106246944320498342266380692743126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24424987777281993369065522770972506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19372200459669903337220078047248818470561 : Int) * 1 * (24424987777281993369065522770972506250000 : Int) = (19372200459669903337220078047248818470561 : Int) * 6106246944320498342266380692743126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK) = N3.frac (19372200459669903337220078047248818470561) (24424987777281993369065522770972506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24424987777281993369065522770972506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872056103170 : Int)-1) * 24424987777281993369065522770972506250000 < (19372200459669903337220078047248818470561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7640854083645241796193166246762539652335 rfl
  have hInt18 : (19372200459669903337220078047248818470561 : Int) * 1099511627776 ≤ (872056103170 : Int) * 24424987777281993369065522770972506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16784133693636751572872356524209966597664 rfl
  have hBridge19 : (rup (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK)) = N3.frac (872056103170) 1099511627776 := root129_rup_cert (872056103170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G019082P03LogUp = N3.frac (436028051585) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872056103170 : Int) * 549755813888 = (436028051585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G019082P03LogArgument / pow2z q11EdgeS000G019082P03LogK)) = q11EdgeS000G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G019082P03LogY_exact : logCoordinate q11EdgeS000G019082P03LogDown = q11EdgeS000G019082P03LogY := by
  have hBridge1 : q11EdgeS000G019082P03LogDown = N3.frac (872056103169) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872056103169 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227455524607 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082P03LogDown - (1 : Rat)) = N3.frac (-227455524607) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872056103169 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971567730945 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082P03LogDown + (1 : Rat)) = N3.frac (1971567730945) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227455524607 : Int) * 1099511627776 * (1971567730945 : Int) = (-227455524607 : Int) * 1099511627776 * (1971567730945 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082P03LogDown - (1 : Rat)) / (q11EdgeS000G019082P03LogDown + (1 : Rat))) = N3.frac (-227455524607) (1971567730945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082P03LogDown = ((q11EdgeS000G019082P03LogDown - (1 : Rat)) / (q11EdgeS000G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082P03LogDown = N3.frac (-227455524607) (1971567730945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt23 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227455524607 : Int) * 1971567730945 = (-227455524607 : Int) * 1971567730945 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082P03LogDown = q11EdgeS000G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082P03LogH0 : Rat := ((617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612 : Rat) / 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125)
def q11EdgeS000G019082P03LogH1 : Rat := ((53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863 : Rat) / 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125)
def q11EdgeS000G019082P03LogH2 : Rat := ((8218367407634134358171555556114010976483384518248419236436328491428341458912 : Rat) / 40700846585978933514597536847891977629121848955551582158238442904184565203125)
def q11EdgeS000G019082P03LogH3 : Rat := ((1511482657085922653296314535870631733680844685262063 : Rat) / 10470804236128611279725167610502278713032174804883125)
def q11EdgeS000G019082P03LogH4 : Rat := ((43223496635807985259063316 : Rat) / 384820852452657975148709475)
def q11EdgeS000G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P03LogP1 : Rat := ((51736015674245582504449 : Rat) / 3887079317703615910593025)
def q11EdgeS000G019082P03LogP2 : Rat := ((2676615317845784594874927588233743443104793601 : Rat) / 15109385622119208195851612713567501750407178650625)
def q11EdgeS000G019082P03LogP3 : Rat := ((138477412037995333608480117718842736315200295105039109626890809230849 : Rat) / 58731380354947956009520255191763315482138310181171114225452298563036890625)
def q11EdgeS000G019082P03LogP4 : Rat := ((7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201 : Rat) / 228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625)
def q11EdgeS000G019082P03LogP5 : Rat := ((370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249 : Rat) / 887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625)
def q11EdgeS000G019082P03LogP6 : Rat := ((19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801 : Rat) / 3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625)
theorem q11EdgeS000G019082P03LogH6_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 6 0 = q11EdgeS000G019082P03LogH6 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082P03LogH5_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 5 1 = q11EdgeS000G019082P03LogH5 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3887079317703615910593025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH6)) = q11EdgeS000G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 5 0 q11EdgeS000G019082P03LogH6 q11EdgeS000G019082P03LogH5 q11EdgeS000G019082P03LogH6_exact hBridge32
theorem q11EdgeS000G019082P03LogH4_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 4 2 = q11EdgeS000G019082P03LogH4 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH4 = N3.frac (43223496635807985259063316) (384820852452657975148709475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42757872494739775016523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (1 : Int) * (42757872494739775016523275 : Int) = (51736015674245582504449 : Int) * 3887079317703615910593025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH5) = N3.frac (51736015674245582504449) (42757872494739775016523275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42757872494739775016523275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384820852452657975148709475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42757872494739775016523275 + (51736015674245582504449 : Int) * 9) * (384820852452657975148709475 : Int) = (43223496635807985259063316 : Int) * 9 * 42757872494739775016523275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH5)) = N3.frac (43223496635807985259063316) (384820852452657975148709475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384820852452657975148709475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384820852452657975148709475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43223496635807985259063316 : Int) * 384820852452657975148709475 = (43223496635807985259063316 : Int) * 384820852452657975148709475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH5)) = q11EdgeS000G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 4 1 q11EdgeS000G019082P03LogH5 q11EdgeS000G019082P03LogH4 q11EdgeS000G019082P03LogH5_exact hBridge32
theorem q11EdgeS000G019082P03LogH3_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 3 3 = q11EdgeS000G019082P03LogH3 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH3 = N3.frac (1511482657085922653296314535870631733680844685262063) (10470804236128611279725167610502278713032174804883125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH4 = N3.frac (43223496635807985259063316) (384820852452657975148709475) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384820852452657975148709475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495829176589801611389309658643182673290310686411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (43223496635807985259063316 : Int) * (1495829176589801611389309658643182673290310686411875 : Int) = (2236211499445863129572125318207008627219142692884 : Int) * 3887079317703615910593025 * 384820852452657975148709475 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH4) = N3.frac (2236211499445863129572125318207008627219142692884) (1495829176589801611389309658643182673290310686411875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495829176589801611389309658643182673290310686411875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10470804236128611279725167610502278713032174804883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495829176589801611389309658643182673290310686411875 + (2236211499445863129572125318207008627219142692884 : Int) * 7) * (10470804236128611279725167610502278713032174804883125 : Int) = (1511482657085922653296314535870631733680844685262063 : Int) * 7 * 1495829176589801611389309658643182673290310686411875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH4)) = N3.frac (1511482657085922653296314535870631733680844685262063) (10470804236128611279725167610502278713032174804883125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10470804236128611279725167610502278713032174804883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10470804236128611279725167610502278713032174804883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511482657085922653296314535870631733680844685262063 : Int) * 10470804236128611279725167610502278713032174804883125 = (1511482657085922653296314535870631733680844685262063 : Int) * 10470804236128611279725167610502278713032174804883125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH4)) = q11EdgeS000G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 3 2 q11EdgeS000G019082P03LogH4 q11EdgeS000G019082P03LogH3 q11EdgeS000G019082P03LogH4_exact hBridge32
theorem q11EdgeS000G019082P03LogH2_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 2 4 = q11EdgeS000G019082P03LogH2 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH2 = N3.frac (8218367407634134358171555556114010976483384518248419236436328491428341458912) (40700846585978933514597536847891977629121848955551582158238442904184565203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH3 = N3.frac (1511482657085922653296314535870631733680844685262063) (10470804236128611279725167610502278713032174804883125) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10470804236128611279725167610502278713032174804883125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (1511482657085922653296314535870631733680844685262063 : Int) * (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) = (78198090438347655252048186535615450659014727138102804788639910591428418287 : Int) * 3887079317703615910593025 * 10470804236128611279725167610502278713032174804883125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH3) = N3.frac (78198090438347655252048186535615450659014727138102804788639910591428418287) (40700846585978933514597536847891977629121848955551582158238442904184565203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40700846585978933514597536847891977629121848955551582158238442904184565203125 + (78198090438347655252048186535615450659014727138102804788639910591428418287 : Int) * 5) * (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) = (8218367407634134358171555556114010976483384518248419236436328491428341458912 : Int) * 5 * 40700846585978933514597536847891977629121848955551582158238442904184565203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH3)) = N3.frac (8218367407634134358171555556114010976483384518248419236436328491428341458912) (40700846585978933514597536847891977629121848955551582158238442904184565203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8218367407634134358171555556114010976483384518248419236436328491428341458912 : Int) * 40700846585978933514597536847891977629121848955551582158238442904184565203125 = (8218367407634134358171555556114010976483384518248419236436328491428341458912 : Int) * 40700846585978933514597536847891977629121848955551582158238442904184565203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH3)) = q11EdgeS000G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 2 3 q11EdgeS000G019082P03LogH3 q11EdgeS000G019082P03LogH2 q11EdgeS000G019082P03LogH3_exact hBridge32
theorem q11EdgeS000G019082P03LogH1_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 1 5 = q11EdgeS000G019082P03LogH1 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH1 = N3.frac (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863) (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH2 = N3.frac (8218367407634134358171555556114010976483384518248419236436328491428341458912) (40700846585978933514597536847891977629121848955551582158238442904184565203125) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40700846585978933514597536847891977629121848955551582158238442904184565203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (8218367407634134358171555556114010976483384518248419236436328491428341458912 : Int) * (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) = (425185585018068609662234354629656188212217046606452622254820322874368790190746685111385947390699488 : Int) * 3887079317703615910593025 * 40700846585978933514597536847891977629121848955551582158238442904184565203125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH2) = N3.frac (425185585018068609662234354629656188212217046606452622254820322874368790190746685111385947390699488) (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 + (425185585018068609662234354629656188212217046606452622254820322874368790190746685111385947390699488 : Int) * 3) * (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) = (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863 : Int) * 3 * 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH2)) = N3.frac (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863) (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863 : Int) * 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 = (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863 : Int) * 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH2)) = q11EdgeS000G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 1 4 q11EdgeS000G019082P03LogH2 q11EdgeS000G019082P03LogH1 q11EdgeS000G019082P03LogH2_exact hBridge32
theorem q11EdgeS000G019082P03LogH0_exact : hsum (q11EdgeS000G019082P03LogY ^ 2) 0 6 = q11EdgeS000G019082P03LogH0 := by
  have hBridge1 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt2 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge6 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge8 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082P03LogH0 = N3.frac (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612) (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082P03LogH1 = N3.frac (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863) (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125) := rfl
  have hInt19 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51736015674245582504449 : Int) * (53160991910813581241265828738942817025835045599392439162644098014946341844225849859188113780168433863 : Int) * (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) = (2750337910756294058722651920564938024166989078490475685429499401747213233957189786775382817083294355672146501279129559756487 : Int) * 3887079317703615910593025 * 158207418977386537894810783152939482512868485658357959621167833076215919162105309522230183498333203125 := rfl
  have hBridge23 : ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH1) = N3.frac (2750337910756294058722651920564938024166989078490475685429499401747213233957189786775382817083294355672146501279129559756487) (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 + (2750337910756294058722651920564938024166989078490475685429499401747213233957189786775382817083294355672146501279129559756487 : Int) * 1) * (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) = (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612 : Int) * 1 * 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH1)) = N3.frac (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612) (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612 : Int) * 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 = (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612 : Int) * 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082P03LogY ^ 2) * q11EdgeS000G019082P03LogH1)) = q11EdgeS000G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 0 5 q11EdgeS000G019082P03LogH1 q11EdgeS000G019082P03LogH0 q11EdgeS000G019082P03LogH1_exact hBridge32
theorem q11EdgeS000G019082P03LogP0_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P03LogP0 := by
  have hBridge1 : q11EdgeS000G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082P03LogP1_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P03LogP1 := by
  have hBridge1 : q11EdgeS000G019082P03LogP1 = N3.frac (51736015674245582504449) (3887079317703615910593025) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51736015674245582504449 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP0 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51736015674245582504449 : Int) * 3887079317703615910593025 = (51736015674245582504449 : Int) * 3887079317703615910593025 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP0 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 0 q11EdgeS000G019082P03LogP0 q11EdgeS000G019082P03LogP1 q11EdgeS000G019082P03LogP0_exact hBridge19
theorem q11EdgeS000G019082P03LogP2_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P03LogP2 := by
  have hBridge1 : q11EdgeS000G019082P03LogP2 = N3.frac (2676615317845784594874927588233743443104793601) (15109385622119208195851612713567501750407178650625) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP1 = N3.frac (51736015674245582504449) (3887079317703615910593025) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15109385622119208195851612713567501750407178650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51736015674245582504449 : Int) * (51736015674245582504449 : Int) * (15109385622119208195851612713567501750407178650625 : Int) = (2676615317845784594874927588233743443104793601 : Int) * 3887079317703615910593025 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP1 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (2676615317845784594874927588233743443104793601) (15109385622119208195851612713567501750407178650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15109385622119208195851612713567501750407178650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15109385622119208195851612713567501750407178650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2676615317845784594874927588233743443104793601 : Int) * 15109385622119208195851612713567501750407178650625 = (2676615317845784594874927588233743443104793601 : Int) * 15109385622119208195851612713567501750407178650625 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP1 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 1 q11EdgeS000G019082P03LogP1 q11EdgeS000G019082P03LogP2 q11EdgeS000G019082P03LogP1_exact hBridge19
theorem q11EdgeS000G019082P03LogP3_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P03LogP3 := by
  have hBridge1 : q11EdgeS000G019082P03LogP3 = N3.frac (138477412037995333608480117718842736315200295105039109626890809230849) (58731380354947956009520255191763315482138310181171114225452298563036890625) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP2 = N3.frac (2676615317845784594874927588233743443104793601) (15109385622119208195851612713567501750407178650625) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (15109385622119208195851612713567501750407178650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58731380354947956009520255191763315482138310181171114225452298563036890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2676615317845784594874927588233743443104793601 : Int) * (51736015674245582504449 : Int) * (58731380354947956009520255191763315482138310181171114225452298563036890625 : Int) = (138477412037995333608480117718842736315200295105039109626890809230849 : Int) * 15109385622119208195851612713567501750407178650625 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP2 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (138477412037995333608480117718842736315200295105039109626890809230849) (58731380354947956009520255191763315482138310181171114225452298563036890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58731380354947956009520255191763315482138310181171114225452298563036890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58731380354947956009520255191763315482138310181171114225452298563036890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138477412037995333608480117718842736315200295105039109626890809230849 : Int) * 58731380354947956009520255191763315482138310181171114225452298563036890625 = (138477412037995333608480117718842736315200295105039109626890809230849 : Int) * 58731380354947956009520255191763315482138310181171114225452298563036890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP2 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 2 q11EdgeS000G019082P03LogP2 q11EdgeS000G019082P03LogP3 q11EdgeS000G019082P03LogP2_exact hBridge19
theorem q11EdgeS000G019082P03LogP4_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P03LogP4 := by
  have hBridge1 : q11EdgeS000G019082P03LogP4 = N3.frac (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201) (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP3 = N3.frac (138477412037995333608480117718842736315200295105039109626890809230849) (58731380354947956009520255191763315482138310181171114225452298563036890625) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (58731380354947956009520255191763315482138310181171114225452298563036890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138477412037995333608480117718842736315200295105039109626890809230849 : Int) * (51736015674245582504449 : Int) * (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 : Int) = (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201 : Int) * 58731380354947956009520255191763315482138310181171114225452298563036890625 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP3 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201) (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201 : Int) * 228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 = (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201 : Int) * 228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP3 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 3 q11EdgeS000G019082P03LogP3 q11EdgeS000G019082P03LogP4 q11EdgeS000G019082P03LogP3_exact hBridge19
theorem q11EdgeS000G019082P03LogP5_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P03LogP5 := by
  have hBridge1 : q11EdgeS000G019082P03LogP5 = N3.frac (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249) (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP4 = N3.frac (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201) (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7164269559726690492765093344792358738878067212025987862378786578316012659215198184810547201 : Int) * (51736015674245582504449 : Int) * (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 : Int) = (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249 : Int) * 228293533877902652084864044953736627002696227501238036971382154511134082485000446641024795812890625 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP4 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249) (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249 : Int) * 887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 = (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249 : Int) * 887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP4 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 4 q11EdgeS000G019082P03LogP4 q11EdgeS000G019082P03LogP5 q11EdgeS000G019082P03LogP4_exact hBridge19
theorem q11EdgeS000G019082P03LogP6_exact : (q11EdgeS000G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P03LogP6 := by
  have hBridge1 : q11EdgeS000G019082P03LogP6 = N3.frac (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801) (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625) := rfl
  have hBridge2 : q11EdgeS000G019082P03LogP5 = N3.frac (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249) (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625) := rfl
  have hBridge3 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hInt4 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge8 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge10 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge9.trans hBridge8
  have hInt11 : (887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370650762236540557750867068125414087528685928187173716313728550531374317816932427494184475440522481406211706997249 : Int) * (51736015674245582504449 : Int) * (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 : Int) = (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801 : Int) * 887395073902265164980522034262676097156555014121511307200265451527281923720283313632753547367833845328448081376783212890625 * 3887079317703615910593025 := rfl
  have hBridge15 : (q11EdgeS000G019082P03LogP5 * (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801) (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801 : Int) * 3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 = (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801 : Int) * 3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 := rfl
  have hBridge19 : (q11EdgeS000G019082P03LogP5 * (q11EdgeS000G019082P03LogY ^ 2)) = q11EdgeS000G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03LogY ^ 2) 5 q11EdgeS000G019082P03LogP5 q11EdgeS000G019082P03LogP6 q11EdgeS000G019082P03LogP5_exact hBridge19
def q11EdgeS000G019082P03LogPositive : QI := ⟨((1269415570813 : Rat) / 1099511627776), ((634707785409 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P03LogPositive_exact : logPos q11EdgeS000G019082P03LogArgument q11EdgeS000G019082P03LogK = q11EdgeS000G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082P03LogArgument q11EdgeS000G019082P03LogK q11EdgeS000G019082P03LogDown q11EdgeS000G019082P03LogUp q11EdgeS000G019082P03LogY q11EdgeS000G019082P03LogH0 q11EdgeS000G019082P03LogP6 q11EdgeS000G019082P03LogPositive
    q11EdgeS000G019082P03LogDown_exact q11EdgeS000G019082P03LogUp_exact q11EdgeS000G019082P03LogY_exact q11EdgeS000G019082P03LogH0_exact q11EdgeS000G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03LogDown = N3.frac (872056103169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P03LogUp = N3.frac (436028051585) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G019082P03LogY = N3.frac (-227455524607) (1971567730945) := rfl
  have hBridge7 : q11EdgeS000G019082P03LogH0 = N3.frac (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612) (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125) := rfl
  have hBridge8 : q11EdgeS000G019082P03LogP6 = N3.frac (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801) (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872056103169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872056103168 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971567730945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971567730944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227455524607 : Int) * 1 < (0 : Int) * 1971567730945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227455524606 rfl
  have hBridge16 : q11EdgeS000G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G019082P03LogY) = N3.frac (227455524607) (1971567730945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227455524607) (1971567730945))
  have hInt18 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227455524607 : Int) * (617715124125026053390224421664599473353659613864697811575213457310153586372113526134273591142992149168286666895389896092959612 : Int) * (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) = (-140502717615535922831416286715184649412192565114903891449365013970487183096011568002231804396295108040755042546054368805631348186723172484 : Int) * 1971567730945 * 614964786214269759331501769744034535329492624786207335889783957908406373138156336347498208325908854812614520394110766533203125 := rfl
  have hBridge22 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0) = N3.frac (-140502717615535922831416286715184649412192565114903891449365013970487183096011568002231804396295108040755042546054368805631348186723172484) (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-140502717615535922831416286715184649412192565114903891449365013970487183096011568002231804396295108040755042546054368805631348186723172484 : Int) * (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) = (-281005435231071845662832573430369298824385130229807782898730027940974366192023136004463608792590216081510085092108737611262696373446344968 : Int) * 1 * 1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) = N3.frac (-281005435231071845662832573430369298824385130229807782898730027940974366192023136004463608792590216081510085092108737611262696373446344968) (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6800676517631812818113832683316512155271025510601213965477452593812406285609232975856818332091577138375247605881548566848207838871278885618942197837730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227455524607 : Int) * (19175993644740734933801541286341070283316020196555338580342040075363834840978523086157357713080962081642641277696795245190713786973260801 : Int) * (6800676517631812818113832683316512155271025510601213965477452593812406285609232975856818332091577138375247605881548566848207838871278885618942197837730712890625 : Int) = (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 1971567730945 * 3449375038397566695224886926065174545202885606869050888242221079781777197791451741779064539725633036372797797065411822611538517372352704668212890625 := rfl
  have hBridge32 : ((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) = N3.frac (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207) (6800676517631812818113832683316512155271025510601213965477452593812406285609232975856818332091577138375247605881548566848207838871278885618942197837730712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971567730945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227455524607 : Int) * (-227455524607 : Int) * (3887079317703615910593025 : Int) = (51736015674245582504449 : Int) * 1971567730945 * 1971567730945 := rfl
  have hBridge37 : (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) = N3.frac (51736015674245582504449) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G019082P03LogY ^ 2) = (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogY) := pow_two q11EdgeS000G019082P03LogY
  have hBridge39 : (q11EdgeS000G019082P03LogY ^ 2) = N3.frac (51736015674245582504449) (3887079317703615910593025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3887079317703615910593025 - (51736015674245582504449 : Int) * 1) * (3887079317703615910593025 : Int) = (3835343302029370328088576 : Int) * 1 * 3887079317703615910593025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2)) = N3.frac (3835343302029370328088576) (3887079317703615910593025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6800676517631812818113832683316512155271025510601213965477452593812406285609232975856818332091577138375247605881548566848207838871278885618942197837730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3887079317703615910593025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6710161280314882768095297548506291515759402072947193669942025794365903346150143625885725736708120507286803593374799133780119610425402516817572580556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3835343302029370328088576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 3887079317703615910593025 * (6710161280314882768095297548506291515759402072947193669942025794365903346150143625885725736708120507286803593374799133780119610425402516817572580556800000000000 : Int) = (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 6800676517631812818113832683316512155271025510601213965477452593812406285609232975856818332091577138375247605881548566848207838871278885618942197837730712890625 * (3835343302029370328088576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))) = N3.frac (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207) (6710161280314882768095297548506291515759402072947193669942025794365903346150143625885725736708120507286803593374799133780119610425402516817572580556800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6710161280314882768095297548506291515759402072947193669942025794365903346150143625885725736708120507286803593374799133780119610425402516817572580556800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * (3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 : Int) = (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 1 * 6710161280314882768095297548506291515759402072947193669942025794365903346150143625885725736708120507286803593374799133780119610425402516817572580556800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2)))) = N3.frac (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207) (3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G019082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G019082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G019082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((436028051585 : Int) * 1099511627776 - (872056103169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872056103169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872056103169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872056103169 : Int) = (1 : Int) * 1099511627776 * (872056103169 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) / q11EdgeS000G019082P03LogDown) = N3.frac (1) (872056103169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-281005435231071845662832573430369298824385130229807782898730027940974366192023136004463608792590216081510085092108737611262696373446344968 : Int) * 3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 - (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125) * (155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000 : Int) = (-35925077128446158124782226224953561368566645451379473380525762603602498173851961088911137437917045570510099210757233299113088692393217127272883815067777007391749 : Int) * 1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 * 3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) = N3.frac (-35925077128446158124782226224953561368566645451379473380525762603602498173851961088911137437917045570510099210757233299113088692393217127272883815067777007391749) (155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G019082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35925077128446158124782226224953561368566645451379473380525762603602498173851961088911137437917045570510099210757233299113088692393217127272883815067777007391749 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000) * (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Int) = (8738139642748632477944420539982806731475200604583141343207931515697669550434575417596232130690387867091296584372442300245810630804213720513849072553908340747817093624239 : Int) * 155004725575273791943001373370495334014042187885080173775660795849852367296068317757960264517957583718325163006957859990320763000826798138485926610862080000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogK : Rat) * L2.lo)) = N3.frac (8738139642748632477944420539982806731475200604583141343207931515697669550434575417596232130690387867091296584372442300245810630804213720513849072553908340747817093624239) (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-281005435231071845662832573430369298824385130229807782898730027940974366192023136004463608792590216081510085092108737611262696373446344968 : Int) * 3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 + (4361685694325001850870560990109877744821503493374901791098205342838498870150074389781982458381788016544301736119637331177516998180790678172884030207 : Int) * 1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125) * (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) = (-179625385640215691833132980269665607665402463738789832288689608390525120000868418966546352821505951956778109990142699093478171014962072783204893782023012615003111 : Int) * 1212444728167544845985340184233498022269285212187855062952534820499738141228971887053311271616565027937789853136376391114861929159033203125 * 3355080640157441384047648774253145757879701036473596834971012897182951673075071812942862868354060253643401796687399566890059805212701258408786290278400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) = N3.frac (-179625385640215691833132980269665607665402463738789832288689608390525120000868418966546352821505951956778109990142699093478171014962072783204893782023012615003111) (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872056103169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-179625385640215691833132980269665607665402463738789832288689608390525120000868418966546352821505951956778109990142699093478171014962072783204893782023012615003111 : Int) * 872056103169 + (1 : Int) * 775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000) * (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) = (-179625385639326960448695695555490393929002678977901979967982492340815183658793094261583406517062666159214151402946942934887642225153460607794800318061412615003111 : Int) * 775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 * 872056103169 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) / q11EdgeS000G019082P03LogDown)) = N3.frac (-179625385639326960448695695555490393929002678977901979967982492340815183658793094261583406517062666159214151402946942934887642225153460607794800318061412615003111) (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G019082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-179625385639326960448695695555490393929002678977901979967982492340815183658793094261583406517062666159214151402946942934887642225153460607794800318061412615003111 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000) * (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Int) = (8738139642776990194514395958195991798206260780488418103703895798471576864382068768587157954376747680283835132185125888115547475207360240323154017742245649374189098176081 : Int) * 775023627876368959715006866852476670070210939425400868878303979249261836480341588789801322589787918591625815034789299951603815004133990692429633054310400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) / q11EdgeS000G019082P03LogDown)) + ((q11EdgeS000G019082P03LogK : Rat) * L2.hi)) = N3.frac (8738139642776990194514395958195991798206260780488418103703895798471576864382068768587157954376747680283835132185125888115547475207360240323154017742245649374189098176081) (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269415570813 : Int) * 7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 ≤ (8738139642748632477944420539982806731475200604583141343207931515697669550434575417596232130690387867091296584372442300245810630804213720513849072553908340747817093624239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5952194309950600985387837565571500736073573978324799470091350674500958221291504583315523746572376505914434995047349546463702935117975494295362530687641729504414179262464 rfl
  have hInt115 : (8738139642748632477944420539982806731475200604583141343207931515697669550434575417596232130690387867091296584372442300245810630804213720513849072553908340747817093624239 : Int) * 1099511627776 < ((1269415570813 : Int)+1) * 7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616395806029564636829026368534716745080829727001380890048336622855114400586831244709879794343521136581910854901764710876178070781770508560395604608358270495585820737535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogK : Rat) * L2.lo))) = N3.frac (1269415570813) 1099511627776 := root129_rdn_cert (1269415570813 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269415570818 : Int)-1) * 7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 < (8738139642776990194514395958195991798206260780488418103703895798471576864382068768587157954376747680283835132185125888115547475207360240323154017742245649374189098176081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6857472951894057984405851936149788039275704477721859661027788823236950276747916277876964674268123939079987632745178555569444083277300878067543088236811055616292978425855 rfl
  have hInt119 : (8738139642776990194514395958195991798206260780488418103703895798471576864382068768587157954376747680283835132185125888115547475207360240323154017742245649374189098176081 : Int) * 1099511627776 ≤ (1269415570818 : Int) * 7568590115980165622216863934106217481154403705326180360139687297356072621878335828025403540915897642496345849949114257339881005899746002855758135296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711117164086107637811011997956429441878699227604320699111898474119122345130419550148438866647773703416358217203935701770436922622445124788215047059188944383707021574144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) / q11EdgeS000G019082P03LogDown)) + ((q11EdgeS000G019082P03LogK : Rat) * L2.hi))) = N3.frac (1269415570818) 1099511627776 := root129_rup_cert (1269415570818 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G019082P03LogPositive.lo = N3.frac (1269415570813) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G019082P03LogPositive.hi = N3.frac (634707785409) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269415570813 : Int) * 1099511627776 = (1269415570813 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogK : Rat) * L2.lo))) = q11EdgeS000G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269415570818 : Int) * 549755813888 = (634707785409 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G019082P03LogY * q11EdgeS000G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G019082P03LogY) * q11EdgeS000G019082P03LogP6) / ((1 : Rat) - (q11EdgeS000G019082P03LogY ^ 2))))) + ((q11EdgeS000G019082P03LogUp - q11EdgeS000G019082P03LogDown) / q11EdgeS000G019082P03LogDown)) + ((q11EdgeS000G019082P03LogK : Rat) * L2.hi))) = q11EdgeS000G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G019082P03LogValue : QI := ⟨((1269415570813 : Rat) / 1099511627776), ((634707785409 : Rat) / 549755813888)⟩
theorem q11EdgeS000G019082P03LogValue_exact : logI q11EdgeS000G019082P03LogArgument = q11EdgeS000G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082P03LogArgument q11EdgeS000G019082P03LogK q11EdgeS000G019082P03LogPositive q11EdgeS000G019082P03LogValue q11EdgeS000G019082P03LogK_exact q11EdgeS000G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03LogArgument = N3.frac (19372200459669903337220078047248818470561) (6106246944320498342266380692743126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6106246944320498342266380692743126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6106246944320498342266380692743126562499 rfl
  have hInt7 : (0 : Int) * 6106246944320498342266380692743126562500 < (19372200459669903337220078047248818470561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19372200459669903337220078047248818470560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P03LogPositive.lo = N3.frac (1269415570813) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G019082P03LogPositive.hi = N3.frac (634707785409) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G019082P03LogValue.lo = N3.frac (1269415570813) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G019082P03LogValue.hi = N3.frac (634707785409) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269415570813 : Int) * 1099511627776 = (1269415570813 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G019082P03LogPositive.lo = q11EdgeS000G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634707785409 : Int) * 549755813888 = (634707785409 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G019082P03LogPositive.hi = q11EdgeS000G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082P03AtanMagnitude : Rat := ((139158325675740527919 : Rat) / 2675977353125000000)
def q11EdgeS000G019082P03AtanReduced : Rat := ((2675977353125000000 : Rat) / 139158325675740527919)
def q11EdgeS000G019082P03AtanRatio : Rat := ((2675977353125000000 : Rat) / 139158325675740527919)
def q11EdgeS000G019082P03AtanDown : Rat := ((21143314287 : Rat) / 1099511627776)
def q11EdgeS000G019082P03AtanUp : Rat := ((1321457143 : Rat) / 68719476736)
def q11EdgeS000G019082P03AtanIndex : Nat := 0
theorem q11EdgeS000G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082P03AtanArgument = q11EdgeS000G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082P03AtanArgument = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2675977353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675977353124999999 rfl
  have hInt5 : (0 : Int) * 2675977353125000000 ≤ (139158325675740527919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139158325675740527919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082P03AtanMagnitude = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hInt8 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139158325675740527919 : Int) * 2675977353125000000 = (139158325675740527919 : Int) * 2675977353125000000 := rfl
  have hBridge11 : q11EdgeS000G019082P03AtanArgument = q11EdgeS000G019082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082P03AtanMagnitude = q11EdgeS000G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G019082P03AtanMagnitude = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2675977353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675977353124999999 rfl
  have hInt5 : (1 : Int) * 2675977353125000000 < (139158325675740527919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136482348322615527918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2675977353125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2675977353125000000 * (139158325675740527919 : Int) = (2675977353125000000 : Int) * 1 * (139158325675740527919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082P03AtanMagnitude) = N3.frac (2675977353125000000) (139158325675740527919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082P03AtanReduced = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hInt14 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2675977353125000000 : Int) * 139158325675740527919 = (2675977353125000000 : Int) * 139158325675740527919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082P03AtanMagnitude) = q11EdgeS000G019082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082P03AtanIndex_exact : atIdx q11EdgeS000G019082P03AtanReduced = q11EdgeS000G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G019082P03AtanReduced = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139158325675740527919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139158325675740527918 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2675977353125000000 : Int) * 8 < (1 : Int) * 139158325675740527919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117750506850740527918 rfl
  have hBridge13 : q11EdgeS000G019082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082P03AtanIndex]
theorem q11EdgeS000G019082P03AtanRatio_exact : (q11EdgeS000G019082P03AtanReduced - (q11EdgeS000G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082P03AtanReduced * ((q11EdgeS000G019082P03AtanIndex : Rat) / 4)) = q11EdgeS000G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G019082P03AtanReduced = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2675977353125000000 : Int) * 1 - (0 : Int) * 139158325675740527919) * (139158325675740527919 : Int) = (2675977353125000000 : Int) * 139158325675740527919 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082P03AtanReduced - ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2675977353125000000) (139158325675740527919) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2675977353125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139158325675740527919 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082P03AtanReduced * ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082P03AtanReduced * ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2675977353125000000 : Int) * 1 * (139158325675740527919 : Int) = (2675977353125000000 : Int) * 139158325675740527919 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P03AtanReduced - ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P03AtanReduced * ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2675977353125000000) (139158325675740527919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082P03AtanRatio = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hInt35 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139158325675740527919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2675977353125000000 : Int) * 139158325675740527919 = (2675977353125000000 : Int) * 139158325675740527919 := rfl
  have hBridge38 : ((q11EdgeS000G019082P03AtanReduced - ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082P03AtanReduced * ((q11EdgeS000G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082P03AtanDown_exact : rdn q11EdgeS000G019082P03AtanRatio = q11EdgeS000G019082P03AtanDown := by
  have hBridge1 : q11EdgeS000G019082P03AtanRatio = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hInt2 : 0 < (139158325675740527919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21143314287 : Int) * 139158325675740527919 ≤ (2675977353125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11297077145284921247 rfl
  have hInt4 : (2675977353125000000 : Int) * 1099511627776 < ((21143314287 : Int)+1) * 139158325675740527919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127861248530455606671 rfl
  have hBridge5 : (rdn q11EdgeS000G019082P03AtanRatio) = N3.frac (21143314287) 1099511627776 := root129_rdn_cert (21143314287 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21143314287 : Int) * 1099511627776 = (21143314287 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082P03AtanRatio) = q11EdgeS000G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082P03AtanUp_exact : rup q11EdgeS000G019082P03AtanRatio = q11EdgeS000G019082P03AtanUp := by
  have hBridge1 : q11EdgeS000G019082P03AtanRatio = N3.frac (2675977353125000000) (139158325675740527919) := rfl
  have hInt2 : 0 < (139158325675740527919 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21143314288 : Int)-1) * 139158325675740527919 < (2675977353125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11297077145284921246 rfl
  have hInt4 : (2675977353125000000 : Int) * 1099511627776 ≤ (21143314288 : Int) * 139158325675740527919 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127861248530455606672 rfl
  have hBridge5 : (rup q11EdgeS000G019082P03AtanRatio) = N3.frac (21143314288) 1099511627776 := root129_rup_cert (21143314288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082P03AtanUp = N3.frac (1321457143) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21143314288 : Int) * 68719476736 = (1321457143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082P03AtanRatio) = q11EdgeS000G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082P03AtanH0 : Rat := ((994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G019082P03AtanH1 : Rat := ((822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G019082P03AtanH2 : Rat := ((136011300107719865241419593038222753400681904091065774465882536170775866557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G019082P03AtanH3 : Rat := ((16071895663219999464942759045181234372392756812231 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G019082P03AtanH4 : Rat := ((13294160658109571196902615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082P03AtanP1 : Rat := ((447039739038858318369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082P03AtanP2 : Rat := ((199844528279930546004823300288466562820161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082P03AtanP3 : Rat := ((89338445770603892528327866011938141765550400614855954629837409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082P03AtanP4 : Rat := ((39937835483427959756593506925660222347722916949670658703925922967877892585628065921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082P03AtanP5 : Rat := ((17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082P03AtanP6 : Rat := ((7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082P03AtanH6_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 6 0 = q11EdgeS000G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082P03AtanH5_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 5 1 = q11EdgeS000G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-447039739038858318369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH6)) = q11EdgeS000G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 5 0 q11EdgeS000G019082P03AtanH6 q11EdgeS000G019082P03AtanH5 q11EdgeS000G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8034c0a4d85e5c75 : q11EdgeS000G019082P03AtanH4 = N3.frac (13294160658109571196902615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanH4_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 4 2 = q11EdgeS000G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH4 = N3.frac (13294160658109571196902615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8034c0a4d85e5c75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-447039739038858318369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-447039739038858318369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH5) = N3.frac (-447039739038858318369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-447039739038858318369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294160658109571196902615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH5)) = N3.frac (13294160658109571196902615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294160658109571196902615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294160658109571196902615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH5)) = q11EdgeS000G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 4 1 q11EdgeS000G019082P03AtanH5 q11EdgeS000G019082P03AtanH4 q11EdgeS000G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_503450e815db8c67 : q11EdgeS000G019082P03AtanH3 = N3.frac (16071895663219999464942759045181234372392756812231) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanH3_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 3 3 = q11EdgeS000G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH3 = N3.frac (16071895663219999464942759045181234372392756812231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_503450e815db8c67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH4 = N3.frac (13294160658109571196902615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8034c0a4d85e5c75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-447039739038858318369 : Int) * (13294160658109571196902615 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-660335345704662185396302099696977688928737215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH4) = N3.frac (-660335345704662185396302099696977688928737215) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-660335345704662185396302099696977688928737215 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16071895663219999464942759045181234372392756812231 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH4)) = N3.frac (16071895663219999464942759045181234372392756812231) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16071895663219999464942759045181234372392756812231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16071895663219999464942759045181234372392756812231 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH4)) = q11EdgeS000G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 3 2 q11EdgeS000G019082P03AtanH4 q11EdgeS000G019082P03AtanH3 q11EdgeS000G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3df773f160bd2d65 : q11EdgeS000G019082P03AtanH2 = N3.frac (136011300107719865241419593038222753400681904091065774465882536170775866557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanH2_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 2 4 = q11EdgeS000G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH2 = N3.frac (136011300107719865241419593038222753400681904091065774465882536170775866557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3df773f160bd2d65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH3 = N3.frac (16071895663219999464942759045181234372392756812231) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_503450e815db8c67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-447039739038858318369 : Int) * (16071895663219999464942759045181234372392756812231 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-7184776043145627298862903796394463606871193671377061896228265751171239 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH3) = N3.frac (-7184776043145627298862903796394463606871193671377061896228265751171239) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-7184776043145627298862903796394463606871193671377061896228265751171239 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136011300107719865241419593038222753400681904091065774465882536170775866557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH3)) = N3.frac (136011300107719865241419593038222753400681904091065774465882536170775866557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136011300107719865241419593038222753400681904091065774465882536170775866557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136011300107719865241419593038222753400681904091065774465882536170775866557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH3)) = q11EdgeS000G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 2 3 q11EdgeS000G019082P03AtanH3 q11EdgeS000G019082P03AtanH2 q11EdgeS000G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc7fbe3b75a69986 : q11EdgeS000G019082P03AtanH1 = N3.frac (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanH1_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 1 5 = q11EdgeS000G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH1 = N3.frac (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7fbe3b75a69986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH2 = N3.frac (136011300107719865241419593038222753400681904091065774465882536170775866557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3df773f160bd2d65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-447039739038858318369 : Int) * (136011300107719865241419593038222753400681904091065774465882536170775866557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-60802456106490930844006769379510176295895876564476550899928750807156517332221275399413765885533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH2) = N3.frac (-60802456106490930844006769379510176295895876564476550899928750807156517332221275399413765885533) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-60802456106490930844006769379510176295895876564476550899928750807156517332221275399413765885533 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH2)) = N3.frac (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH2)) = q11EdgeS000G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 1 4 q11EdgeS000G019082P03AtanH2 q11EdgeS000G019082P03AtanH1 q11EdgeS000G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bda60d2acc7aab9a : q11EdgeS000G019082P03AtanH0 = N3.frac (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanH0_exact : hsum (-q11EdgeS000G019082P03AtanDown ^ 2) 0 6 = q11EdgeS000G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge8 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (-447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082P03AtanH0 = N3.frac (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bda60d2acc7aab9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082P03AtanH1 = N3.frac (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7fbe3b75a69986
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-447039739038858318369 : Int) * (822172601461230908929551336567139033593153553477617886776911232759133124873549947932642162172925161 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-122514608400709309616149621385294246794283652281468863082072963892972444656910944662020726167390039781680344579382860803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH1) = N3.frac (-122514608400709309616149621385294246794283652281468863082072963892972444656910944662020726167390039781680344579382860803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-122514608400709309616149621385294246794283652281468863082072963892972444656910944662020726167390039781680344579382860803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH1)) = N3.frac (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082P03AtanDown ^ 2)) * q11EdgeS000G019082P03AtanH1)) = q11EdgeS000G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082P03AtanDown ^ 2) 0 5 q11EdgeS000G019082P03AtanH1 q11EdgeS000G019082P03AtanH0 q11EdgeS000G019082P03AtanH1_exact hBridge33
theorem q11EdgeS000G019082P03AtanP0_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a43eeda344f6b270 : q11EdgeS000G019082P03AtanP1 = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP1_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP1 = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a43eeda344f6b270
  have hBridge2 : q11EdgeS000G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP0 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (447039739038858318369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (447039739038858318369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP0 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 0 q11EdgeS000G019082P03AtanP0 q11EdgeS000G019082P03AtanP1 q11EdgeS000G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db6cc5281843c255 : q11EdgeS000G019082P03AtanP2 = N3.frac (199844528279930546004823300288466562820161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP2_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP2 = N3.frac (199844528279930546004823300288466562820161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db6cc5281843c255
  have hBridge2 : q11EdgeS000G019082P03AtanP1 = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a43eeda344f6b270
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (447039739038858318369 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (199844528279930546004823300288466562820161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP1 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (199844528279930546004823300288466562820161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199844528279930546004823300288466562820161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (199844528279930546004823300288466562820161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP1 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 1 q11EdgeS000G019082P03AtanP1 q11EdgeS000G019082P03AtanP2 q11EdgeS000G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0342c4f587abe33f : q11EdgeS000G019082P03AtanP3 = N3.frac (89338445770603892528327866011938141765550400614855954629837409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP3_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP3 = N3.frac (89338445770603892528327866011938141765550400614855954629837409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0342c4f587abe33f
  have hBridge2 : q11EdgeS000G019082P03AtanP2 = N3.frac (199844528279930546004823300288466562820161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db6cc5281843c255
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199844528279930546004823300288466562820161 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (89338445770603892528327866011938141765550400614855954629837409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP2 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (89338445770603892528327866011938141765550400614855954629837409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89338445770603892528327866011938141765550400614855954629837409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (89338445770603892528327866011938141765550400614855954629837409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP2 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 2 q11EdgeS000G019082P03AtanP2 q11EdgeS000G019082P03AtanP3 q11EdgeS000G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0a12536eeb50fca : q11EdgeS000G019082P03AtanP4 = N3.frac (39937835483427959756593506925660222347722916949670658703925922967877892585628065921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP4_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP4 = N3.frac (39937835483427959756593506925660222347722916949670658703925922967877892585628065921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0a12536eeb50fca
  have hBridge2 : q11EdgeS000G019082P03AtanP3 = N3.frac (89338445770603892528327866011938141765550400614855954629837409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0342c4f587abe33f
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89338445770603892528327866011938141765550400614855954629837409 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (39937835483427959756593506925660222347722916949670658703925922967877892585628065921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP3 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (39937835483427959756593506925660222347722916949670658703925922967877892585628065921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39937835483427959756593506925660222347722916949670658703925922967877892585628065921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (39937835483427959756593506925660222347722916949670658703925922967877892585628065921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP3 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 3 q11EdgeS000G019082P03AtanP3 q11EdgeS000G019082P03AtanP4 q11EdgeS000G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7aeaa40f4f103027 : q11EdgeS000G019082P03AtanP5 = N3.frac (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP5_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP5 = N3.frac (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7aeaa40f4f103027
  have hBridge2 : q11EdgeS000G019082P03AtanP4 = N3.frac (39937835483427959756593506925660222347722916949670658703925922967877892585628065921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d0a12536eeb50fca
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39937835483427959756593506925660222347722916949670658703925922967877892585628065921 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP4 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP4 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 4 q11EdgeS000G019082P03AtanP4 q11EdgeS000G019082P03AtanP5 q11EdgeS000G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef43e24a95e6af82 : q11EdgeS000G019082P03AtanP6 = N3.frac (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanP6_exact : (q11EdgeS000G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G019082P03AtanP6 = N3.frac (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef43e24a95e6af82
  have hBridge2 : q11EdgeS000G019082P03AtanP5 = N3.frac (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7aeaa40f4f103027
  have hBridge3 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21143314287 : Int) * (21143314287 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (447039739038858318369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082P03AtanDown ^ 2) = (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanDown) := pow_two q11EdgeS000G019082P03AtanDown
  have hBridge10 : (q11EdgeS000G019082P03AtanDown ^ 2) = N3.frac (447039739038858318369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17853799552288491081073853548839668440043531373006593131988771684509332910227174250807754598379937202849 : Int) * (447039739038858318369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082P03AtanP5 * (q11EdgeS000G019082P03AtanDown ^ 2)) = N3.frac (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082P03AtanP5 * (q11EdgeS000G019082P03AtanDown ^ 2)) = q11EdgeS000G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082P03AtanDown ^ 2) 5 q11EdgeS000G019082P03AtanP5 q11EdgeS000G019082P03AtanP6 q11EdgeS000G019082P03AtanP5_exact hBridge19
def q11EdgeS000G019082P03AtanSeries : QI := ⟨((330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Rat) / (5005 * 2 ^ 520)), ((330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G019082P03AtanShifted : QI := ⟨((330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Rat) / (5005 * 2 ^ 520)), ((330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G019082P03AtanPositive : QI := ⟨((508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G019082P03AtanValue : QI := ⟨((106623007341 : Rat) / 68719476736), ((852984058729 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_acde8b6b5e8f2c7a : q11EdgeS000G019082P03AtanSeries.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15b9d5f63eb45146 : q11EdgeS000G019082P03AtanSeries.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanSeries_exact : atser q11EdgeS000G019082P03AtanRatio = q11EdgeS000G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082P03AtanRatio q11EdgeS000G019082P03AtanDown q11EdgeS000G019082P03AtanUp q11EdgeS000G019082P03AtanH0 q11EdgeS000G019082P03AtanP6 q11EdgeS000G019082P03AtanSeries
    q11EdgeS000G019082P03AtanDown_exact q11EdgeS000G019082P03AtanUp_exact q11EdgeS000G019082P03AtanH0_exact q11EdgeS000G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03AtanDown = N3.frac (21143314287) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082P03AtanUp = N3.frac (1321457143) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G019082P03AtanH0 = N3.frac (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bda60d2acc7aab9a
  have hBridge7 : q11EdgeS000G019082P03AtanP6 = N3.frac (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef43e24a95e6af82
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21143314287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21143314287 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (21143314287 : Int) * (994043688455059097707912731599774277370142446586969583576721779304256362031826948987751440286685675063041040864928402088957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (21017378120014027977997040210982703844695233578147408384472142156987744459258171079244345215418308609438635264986791521119525183028659 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) = N3.frac (21017378120014027977997040210982703844695233578147408384472142156987744459258171079244345215418308609438635264986791521119525183028659) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21143314287 : Int) * (7981357892707132532686219179160493923886089740406792169314782933432511055501982491566035987988943733595878347861533775833281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) = N3.frac (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat)) = N3.frac (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((21017378120014027977997040210982703844695233578147408384472142156987744459258171079244345215418308609438635264986791521119525183028659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) - ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat))) = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((21017378120014027977997040210982703844695233578147408384472142156987744459258171079244345215418308609438635264986791521119525183028659 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (168752358362534928385147032458757483846877451768907050065312972996747380950080516370752025708802794440576856556654722980308865497385647 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (330309863908550926831416002919773234340347121557626160381680910563919839780651718496641088038174415752925535568676350069336959589468643835512461010141953347887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) + ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat))) = N3.frac (330309863908550926831416002919773234340347121557626160381680910563919839780651718496641088038174415752925535568676350069336959589468643835512461010141953347887) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1321457143 : Int) * 1099511627776 - (21143314287 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082P03AtanUp - q11EdgeS000G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((330309863908550926831416002919773234340347121557626160381680910563919839780651718496641088038174415752925535568676350069336959589468643835512461010141953347887 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) + ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P03AtanUp - q11EdgeS000G019082P03AtanDown)) = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082P03AtanSeries.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acde8b6b5e8f2c7a
  have hBridge52 : q11EdgeS000G019082P03AtanSeries.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b9d5f63eb45146
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) - ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat))) = q11EdgeS000G019082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanH0) + ((q11EdgeS000G019082P03AtanDown * q11EdgeS000G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G019082P03AtanUp - q11EdgeS000G019082P03AtanDown)) = q11EdgeS000G019082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3b9a81f96d604e4 : q11EdgeS000G019082P03AtanShifted.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_294b6708e7f90232 : q11EdgeS000G019082P03AtanShifted.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanShifted_exact : atanS q11EdgeS000G019082P03AtanReduced = q11EdgeS000G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082P03AtanReduced q11EdgeS000G019082P03AtanRatio q11EdgeS000G019082P03AtanIndex q11EdgeS000G019082P03AtanSeries q11EdgeS000G019082P03AtanShifted
    q11EdgeS000G019082P03AtanIndex_exact q11EdgeS000G019082P03AtanRatio_exact q11EdgeS000G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03AtanSeries.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acde8b6b5e8f2c7a
  have hBridge5 : q11EdgeS000G019082P03AtanSeries.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15b9d5f63eb45146
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082P03AtanSeries.lo) = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082P03AtanSeries.hi) = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082P03AtanShifted.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b9a81f96d604e4
  have hBridge17 : q11EdgeS000G019082P03AtanShifted.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294b6708e7f90232
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082P03AtanSeries.lo) = q11EdgeS000G019082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082P03AtanSeries.hi) = q11EdgeS000G019082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9c974ffe180be752 : q11EdgeS000G019082P03AtanPositive.lo = N3.frac (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7a0c6e212ab3f56 : q11EdgeS000G019082P03AtanPositive.hi = N3.frac (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082P03AtanPositive_exact : atanP q11EdgeS000G019082P03AtanMagnitude = q11EdgeS000G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082P03AtanMagnitude q11EdgeS000G019082P03AtanReduced q11EdgeS000G019082P03AtanShifted q11EdgeS000G019082P03AtanPositive
    q11EdgeS000G019082P03AtanReduced_exact q11EdgeS000G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03AtanMagnitude = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2675977353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675977353124999999 rfl
  have hInt7 : (1 : Int) * 2675977353125000000 < (139158325675740527919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136482348322615527918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082P03AtanShifted.lo = N3.frac (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3b9a81f96d604e4
  have hBridge24 : q11EdgeS000G019082P03AtanShifted.hi = N3.frac (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294b6708e7f90232
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (330309863924175278325747544037838128475461918917897894085719091173969920363576704049434014966876547798758312884331283859599599737060360953787298878099935678767 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P03AtanShifted.hi) = N3.frac (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (330309863908550926831286063603834082445490558342632917119118814926057781352101427507433592554842853755320056508880571917617715409920019698817623183708966399697 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P03AtanShifted.lo) = N3.frac (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082P03AtanPositive.lo = N3.frac (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c974ffe180be752
  have hBridge46 : q11EdgeS000G019082P03AtanPositive.hi = N3.frac (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a0c6e212ab3f56
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082P03AtanShifted.hi) = q11EdgeS000G019082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082P03AtanShifted.lo) = q11EdgeS000G019082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082P03AtanValue_exact : atanI q11EdgeS000G019082P03AtanArgument = q11EdgeS000G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082P03AtanArgument q11EdgeS000G019082P03AtanMagnitude q11EdgeS000G019082P03AtanPositive q11EdgeS000G019082P03AtanValue
    q11EdgeS000G019082P03AtanMagnitude_exact q11EdgeS000G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03AtanArgument = N3.frac (139158325675740527919) (2675977353125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2675977353125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2675977353124999999 rfl
  have hInt7 : (0 : Int) * 2675977353125000000 ≤ (139158325675740527919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139158325675740527919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082P03AtanPositive.lo = N3.frac (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c974ffe180be752
  have hBridge10 : q11EdgeS000G019082P03AtanPositive.hi = N3.frac (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a0c6e212ab3f56
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1705968117456 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8821732163636291487346232802724806813308798971679600686638221525460048117934788358700174788229673574508413316415622355597335728245828215756095246979987448901416527748661248 rfl
  have hInt13 : (508397016625519567666587040420077297141717724594018209620297581543742143349947583652946280940271339129418503610857362765220236673705836758405699747211842040153260616579156173 : Int) * 1099511627776 < ((1705968117456 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 318844667686767509700974055849717868323577069837231184740639244420962944902173134585115161453593332556295343764753140752425311651997299628882090364716550151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G019082P03AtanPositive.lo) = N3.frac (1705968117456) 1099511627776 := root129_rdn_cert (1705968117456 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1705968117458 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8821733967726399785446307226086737885271036208792566766062556994513577877699331338161437127996820502594669943587118669546664190756943318171927286164545727319828135344603135 rfl
  have hInt17 : (508397016625817578522840802878046739510962917967198044169203604291563097633595569122288694489585778242951939124911225566984444598041817087750623998181488947669260077352482611 : Int) * 1099511627776 ≤ (1705968117458 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318844665882677401402873981426355937251614832600118218661214908951909415142408591605653899113826185628209087137581644438475983189486184526466258325531991872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G019082P03AtanPositive.hi) = N3.frac (1705968117458) 1099511627776 := root129_rup_cert (1705968117458 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082P03AtanValue.lo = N3.frac (106623007341) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G019082P03AtanValue.hi = N3.frac (852984058729) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705968117456 : Int) * 68719476736 = (106623007341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082P03AtanPositive.lo) = q11EdgeS000G019082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705968117458 : Int) * 549755813888 = (852984058729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082P03AtanPositive.hi) = q11EdgeS000G019082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082P03 : EV := ⟨⟨((-192328787067 : Rat) / 274877906944), ((-384657574131 : Rat) / 549755813888)⟩, ⟨((1269415570813 : Rat) / 2199023255552), ((634707785409 : Rat) / 1099511627776)⟩, ⟨((106623007341 : Rat) / 68719476736), ((852984058729 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G019082P03AtU_exact : edge q11EdgeS000G019082P03U q11EdgeS000G019082Y = q11EdgeS000G019082P03 := by
  refine q11Edge082_exact q11EdgeS000G019082P03U q11EdgeS000G019082Y q11EdgeS000G019082P03LogArgument q11EdgeS000G019082P03AtanArgument q11EdgeS000G019082P03LogValue q11EdgeS000G019082P03AtanValue q11EdgeS000G019082P03
    q11EdgeS000G019082P03LogArgument_exact q11EdgeS000G019082P03AtanArgument_exact q11EdgeS000G019082P03LogValue_exact q11EdgeS000G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082P03U = N3.frac (139158325675740527919) (78142478488466811250) := rfl
  have hBridge5 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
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
  have hInt17 : 0 < (78142478488466811250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78142478488466811249 rfl
  have hInt18 : (0 : Int) * 78142478488466811250 ≤ (139158325675740527919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139158325675740527919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082P03LogValue.lo = N3.frac (1269415570813) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G019082P03LogValue.hi = N3.frac (634707785409) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269415570813 : Int) * (2199023255552 : Int) = (1269415570813 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) = N3.frac (1269415570813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634707785409 : Int) * (1099511627776 : Int) = (634707785409 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) = N3.frac (634707785409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082P03AtanValue.lo = N3.frac (106623007341) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G019082P03AtanValue.hi = N3.frac (852984058729) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269415570813 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929607684739 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929607684739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139158325675740527919 : Int) * (-929607684739 : Int) * (171837127442610415360079298560000 : Int) = (-129362648943580889818091179728141 : Int) * 78142478488466811250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129362648943580889818091179728141) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134247755814539387000061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (106623007341 : Int) * (134247755814539387000061952 : Int) = (7133018824164915607265625 : Int) * 62513982790773449 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.lo) = N3.frac (7133018824164915607265625) (134247755814539387000061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134247755814539387000061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171837127442610415360079298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129362648943580889818091179728141 : Int) * 134247755814539387000061952 + (7133018824164915607265625 : Int) * 171837127442610415360079298560000) * (171837127442610415360079298560000 : Int) = (-120232384848649797840791179728141 : Int) * 171837127442610415360079298560000 * 134247755814539387000061952 := rfl
  have hBridge57 : ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.lo)) = N3.frac (-120232384848649797840791179728141) (171837127442610415360079298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634707785409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464803842367 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-464803842367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78142478488466811250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139158325675740527919 : Int) * (-464803842367 : Int) * (85918563721305207680039649280000 : Int) = (-64681324471442549094856238544273 : Int) * 78142478488466811250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64681324471442549094856238544273) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (852984058729 : Int) * (1073982046516315096000495616 : Int) = (57064150593386224291953125 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.hi) = N3.frac (57064150593386224291953125) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85918563721305207680039649280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64681324471442549094856238544273 : Int) * 1073982046516315096000495616 + (57064150593386224291953125 : Int) * 85918563721305207680039649280000) * (85918563721305207680039649280000 : Int) = (-60116192423971651151499988544273 : Int) * 85918563721305207680039649280000 * 1073982046516315096000495616 := rfl
  have hBridge77 : ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.hi)) = N3.frac (-60116192423971651151499988544273) (85918563721305207680039649280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171837127442610415360079298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-769315148268 : Int) * 171837127442610415360079298560000 ≤ (-120232384848649797840791179728141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129624733998830065332154829635584 rfl
  have hInt80 : (-120232384848649797840791179728141 : Int) * 1099511627776 < ((-769315148268 : Int)+1) * 171837127442610415360079298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42212393443780350027924468924415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.lo))) = N3.frac (-769315148268) 1099511627776 := root129_rdn_cert (-769315148268 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85918563721305207680039649280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-769315148262 : Int)-1) * 85918563721305207680039649280000 < (-60116192423971651151499988544273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23619577779531863202762328113151 rfl
  have hInt84 : (-60116192423971651151499988544273 : Int) * 1099511627776 ≤ (-769315148262 : Int) * 85918563721305207680039649280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62298985941773344477277321166848 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.hi))) = N3.frac (-769315148262) 1099511627776 := root129_rup_cert (-769315148262 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082P03.g.lo = N3.frac (-192328787067) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-769315148268 : Int) * 274877906944 = (-192328787067 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.lo))) = q11EdgeS000G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082P03.g.hi = N3.frac (-384657574131) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-769315148262 : Int) * 549755813888 = (-384657574131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082P03AtanValue.hi))) = q11EdgeS000G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082P03.l.lo = N3.frac (1269415570813) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269415570813 : Int) * 2199023255552 = (1269415570813 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.lo) = q11EdgeS000G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082P03.l.hi = N3.frac (634707785409) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634707785409 : Int) * 1099511627776 = (634707785409 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082P03LogValue.hi) = q11EdgeS000G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082P03.a.lo = N3.frac (106623007341) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106623007341 : Int) * 68719476736 = (106623007341 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G019082P03AtanValue.lo = q11EdgeS000G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082P03.a.hi = N3.frac (852984058729) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (852984058729 : Int) * 549755813888 = (852984058729 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G019082P03AtanValue.hi = q11EdgeS000G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082P03_exact : edge (q11EdgeS000G019082X - pinnedEdge 3) q11EdgeS000G019082Y = q11EdgeS000G019082P03 := by
  rw [q11EdgeS000G019082P03U_exact]
  exact q11EdgeS000G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
