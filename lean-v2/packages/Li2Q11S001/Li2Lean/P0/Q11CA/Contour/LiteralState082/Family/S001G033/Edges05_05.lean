/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G033.Coordinates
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
def q11EdgeS001G033082P05U : Rat := ((3820337485833500179477 : Rat) / 2507961874918552302500)
def q11EdgeS001G033082P05LogArgument : Rat := ((14699360676315579508365769139878191211993529 : Rat) / 6289872766044980184733568102428051506250000)
def q11EdgeS001G033082P05AtanArgument : Rat := ((3820337485833500179477 : Rat) / 323082297025000000000)
theorem q11EdgeS001G033082P05U_exact : q11EdgeS001G033082X - pinnedEdge 5 = q11EdgeS001G033082P05U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (28 : Int) * 5015923749837104605000) * (2507961874918552302500 : Int) = (3820337485833500179477 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 5) = N3.frac (3820337485833500179477) (2507961874918552302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P05U = N3.frac (3820337485833500179477) (2507961874918552302500) := rfl
  have hInt9 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3820337485833500179477 : Int) * 2507961874918552302500 = (3820337485833500179477 : Int) * 2507961874918552302500 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 5) = q11EdgeS001G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P05LogArgument_exact : q11EdgeS001G033082P05U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P05LogArgument := by
  have hBridge1 : q11EdgeS001G033082P05U = N3.frac (3820337485833500179477) (2507961874918552302500) := rfl
  have hInt2 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3820337485833500179477 : Int) * (3820337485833500179477 : Int) * (6289872766044980184733568102428051506250000 : Int) = (14594978505664629184515144139878191211993529 : Int) * 2507961874918552302500 * 2507961874918552302500 := rfl
  have hBridge6 : (q11EdgeS001G033082P05U * q11EdgeS001G033082P05U) = N3.frac (14594978505664629184515144139878191211993529) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05U ^ 2) = (q11EdgeS001G033082P05U * q11EdgeS001G033082P05U) := pow_two q11EdgeS001G033082P05U
  have hBridge8 : (q11EdgeS001G033082P05U ^ 2) = N3.frac (14594978505664629184515144139878191211993529) (6289872766044980184733568102428051506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14594978505664629184515144139878191211993529 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 6289872766044980184733568102428051506250000) * (6289872766044980184733568102428051506250000 : Int) = (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P05U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P05LogArgument = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := rfl
  have hInt23 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 = (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P05U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P05AtanArgument_exact : q11EdgeS001G033082P05U / q11EdgeS001G033082Y = q11EdgeS001G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P05U = N3.frac (3820337485833500179477) (2507961874918552302500) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3820337485833500179477 : Int) * 1003184749967420921 * (323082297025000000000 : Int) = (3820337485833500179477 : Int) * 2507961874918552302500 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P05U / q11EdgeS001G033082Y) = N3.frac (3820337485833500179477) (323082297025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P05AtanArgument = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hInt10 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3820337485833500179477 : Int) * 323082297025000000000 = (3820337485833500179477 : Int) * 323082297025000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P05U / q11EdgeS001G033082Y) = q11EdgeS001G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P05LogK : Int := 1
def q11EdgeS001G033082P05LogDown : Rat := ((1284773045945 : Rat) / 1099511627776)
def q11EdgeS001G033082P05LogUp : Rat := ((642386522973 : Rat) / 549755813888)
def q11EdgeS001G033082P05LogY : Rat := ((185261418169 : Rat) / 2384284673721)
theorem q11EdgeS001G033082P05LogK_exact : logRed q11EdgeS001G033082P05LogArgument = q11EdgeS001G033082P05LogK := by
  have hBridge1 : q11EdgeS001G033082P05LogArgument = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := rfl
  have hInt2 : (6289872766044980184733568102428051506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1592837827233400492571971591345036512191431 : Int) * 14699360676315579508365769139878191211993529 + (3722443774662382390717432716708911042423757 : Int) * 6289872766044980184733568102428051506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P05LogArgument.num = (14699360676315579508365769139878191211993529 : Int) ∧ q11EdgeS001G033082P05LogArgument.den = (6289872766044980184733568102428051506250000 : Nat) := N3.canonical hInt2 (-1592837827233400492571971591345036512191431) (3722443774662382390717432716708911042423757) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14699360676315579508365769139878191211993529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14699360676315579508365769139878191211993529 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14699360676315579508365769139878191211993529 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6289872766044980184733568102428051506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6289872766044980184733568102428051506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6289872766044980184733568102428051506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12579745532089960369467136204856103012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14699360676315579508365769139878191211993529 : Int) * 1 * (12579745532089960369467136204856103012500000 : Int) = (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P05LogArgument / pow2z (1 : Int)) = N3.frac (14699360676315579508365769139878191211993529) (12579745532089960369467136204856103012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12579745532089960369467136204856103012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12579745532089960369467136204856103012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14699360676315579508365769139878191211993529 : Int) * 3 ≤ (4 : Int) * 12579745532089960369467136204856103012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6220900099413102952771237399789838414019413 rfl
  have hBridge42 : (q11EdgeS001G033082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12579745532089960369467136204856103012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12579745532089960369467136204856103012499999 rfl
  have hInt45 : (2 : Int) * 12579745532089960369467136204856103012500000 ≤ (14699360676315579508365769139878191211993529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18938590964766817786163035009922367610980587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14699360676315579508365769139878191211993529 : Int) - (Nat.log2 6289872766044980184733568102428051506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G033082P05LogDown_exact : rdn (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK) = q11EdgeS001G033082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogArgument = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := rfl
  have hInt10 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12579745532089960369467136204856103012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14699360676315579508365769139878191211993529 : Int) * 1 * (12579745532089960369467136204856103012500000 : Int) = (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK) = N3.frac (14699360676315579508365769139878191211993529) (12579745532089960369467136204856103012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12579745532089960369467136204856103012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284773045945 : Int) * 12579745532089960369467136204856103012500000 ≤ (14699360676315579508365769139878191211993529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6043949877366478096534486069267955456161504 rfl
  have hInt18 : (14699360676315579508365769139878191211993529 : Int) * 1099511627776 < ((1284773045945 : Int)+1) * 12579745532089960369467136204856103012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6535795654723482272932650135588147556338495 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK)) = N3.frac (1284773045945) 1099511627776 := root129_rdn_cert (1284773045945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P05LogDown = N3.frac (1284773045945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284773045945 : Int) * 1099511627776 = (1284773045945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK)) = q11EdgeS001G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P05LogUp_exact : rup (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK) = q11EdgeS001G033082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogArgument = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := rfl
  have hInt10 : (6289872766044980184733568102428051506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12579745532089960369467136204856103012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14699360676315579508365769139878191211993529 : Int) * 1 * (12579745532089960369467136204856103012500000 : Int) = (14699360676315579508365769139878191211993529 : Int) * 6289872766044980184733568102428051506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK) = N3.frac (14699360676315579508365769139878191211993529) (12579745532089960369467136204856103012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12579745532089960369467136204856103012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284773045946 : Int)-1) * 12579745532089960369467136204856103012500000 < (14699360676315579508365769139878191211993529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6043949877366478096534486069267955456161503 rfl
  have hInt18 : (14699360676315579508365769139878191211993529 : Int) * 1099511627776 ≤ (1284773045946 : Int) * 12579745532089960369467136204856103012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6535795654723482272932650135588147556338496 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK)) = N3.frac (1284773045946) 1099511627776 := root129_rup_cert (1284773045946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P05LogUp = N3.frac (642386522973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284773045946 : Int) * 549755813888 = (642386522973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P05LogArgument / pow2z q11EdgeS001G033082P05LogK)) = q11EdgeS001G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P05LogY_exact : logCoordinate q11EdgeS001G033082P05LogDown = q11EdgeS001G033082P05LogY := by
  have hBridge1 : q11EdgeS001G033082P05LogDown = N3.frac (1284773045945) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1284773045945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (185261418169 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P05LogDown - (1 : Rat)) = N3.frac (185261418169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1284773045945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2384284673721 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P05LogDown + (1 : Rat)) = N3.frac (2384284673721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185261418169 : Int) * 1099511627776 * (2384284673721 : Int) = (185261418169 : Int) * 1099511627776 * (2384284673721 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P05LogDown - (1 : Rat)) / (q11EdgeS001G033082P05LogDown + (1 : Rat))) = N3.frac (185261418169) (2384284673721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P05LogDown = ((q11EdgeS001G033082P05LogDown - (1 : Rat)) / (q11EdgeS001G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P05LogDown = N3.frac (185261418169) (2384284673721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt23 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185261418169 : Int) * 2384284673721 = (185261418169 : Int) * 2384284673721 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P05LogDown = q11EdgeS001G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P05LogH0 : Rat := ((84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996 : Rat) / 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755)
def q11EdgeS001G033082P05LogH1 : Rat := ((4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881 : Rat) / 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555)
def q11EdgeS001G033082P05LogH2 : Rat := ((526202924422782508985510104957202777560231126938691037802216128815527093536 : Rat) / 2619664097399195430252292165126528985289078905316740177963138806880362172355)
def q11EdgeS001G033082P05LogH3 : Rat := ((13228358663216422281544950943328298829964726809333 : Rat) / 92163591330474746810585477439719103877008793657431)
def q11EdgeS001G033082P05LogH4 : Rat := ((775825229584040882193300 : Rat) / 6948105273194378856427139)
def q11EdgeS001G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P05LogP1 : Rat := ((34321793061989083312561 : Rat) / 5684813405340855427985841)
def q11EdgeS001G033082P05LogP2 : Rat := ((1177985478990001975269592333677628640820378721 : Rat) / 32317103453543093037478024556784620839990096477281)
def q11EdgeS001G033082P05LogP3 : Rat := ((40430573839922936862892375184615212881853655109371683230961236414481 : Rat) / 183716702934489030173537372619263071695597741411823337155856487755246178321)
def q11EdgeS001G033082P05LogP4 : Rat := ((1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841 : Rat) / 1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961)
def q11EdgeS001G033082P05LogP5 : Rat := ((47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801 : Rat) / 5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201)
def q11EdgeS001G033082P05LogP6 : Rat := ((1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361 : Rat) / 33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041)
theorem q11EdgeS001G033082P05LogH6_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 6 0 = q11EdgeS001G033082P05LogH6 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P05LogH5_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 5 1 = q11EdgeS001G033082P05LogH5 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5684813405340855427985841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH6)) = q11EdgeS001G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 5 0 q11EdgeS001G033082P05LogH6 q11EdgeS001G033082P05LogH5 q11EdgeS001G033082P05LogH6_exact hBridge32
theorem q11EdgeS001G033082P05LogH4_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 4 2 = q11EdgeS001G033082P05LogH4 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH4 = N3.frac (775825229584040882193300) (6948105273194378856427139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62532947458749409707844251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (1 : Int) * (62532947458749409707844251 : Int) = (34321793061989083312561 : Int) * 5684813405340855427985841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH5) = N3.frac (34321793061989083312561) (62532947458749409707844251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62532947458749409707844251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6948105273194378856427139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62532947458749409707844251 + (34321793061989083312561 : Int) * 9) * (6948105273194378856427139 : Int) = (775825229584040882193300 : Int) * 9 * 62532947458749409707844251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH5)) = N3.frac (775825229584040882193300) (6948105273194378856427139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6948105273194378856427139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6948105273194378856427139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775825229584040882193300 : Int) * 6948105273194378856427139 = (775825229584040882193300 : Int) * 6948105273194378856427139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH5)) = q11EdgeS001G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 4 1 q11EdgeS001G033082P05LogH5 q11EdgeS001G033082P05LogH4 q11EdgeS001G033082P05LogH5_exact hBridge32
theorem q11EdgeS001G033082P05LogH3_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 3 3 = q11EdgeS001G033082P05LogH3 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH3 = N3.frac (13228358663216422281544950943328298829964726809333) (92163591330474746810585477439719103877008793657431) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH4 = N3.frac (775825229584040882193300) (6948105273194378856427139) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6948105273194378856427139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13166227332924963830083639634245586268144113379633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (775825229584040882193300 : Int) * (13166227332924963830083639634245586268144113379633 : Int) = (8875904327351207351615901297530365974373347100 : Int) * 5684813405340855427985841 * 6948105273194378856427139 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH4) = N3.frac (8875904327351207351615901297530365974373347100) (13166227332924963830083639634245586268144113379633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13166227332924963830083639634245586268144113379633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92163591330474746810585477439719103877008793657431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13166227332924963830083639634245586268144113379633 + (8875904327351207351615901297530365974373347100 : Int) * 7) * (92163591330474746810585477439719103877008793657431 : Int) = (13228358663216422281544950943328298829964726809333 : Int) * 7 * 13166227332924963830083639634245586268144113379633 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH4)) = N3.frac (13228358663216422281544950943328298829964726809333) (92163591330474746810585477439719103877008793657431) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92163591330474746810585477439719103877008793657431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92163591330474746810585477439719103877008793657431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13228358663216422281544950943328298829964726809333 : Int) * 92163591330474746810585477439719103877008793657431 = (13228358663216422281544950943328298829964726809333 : Int) * 92163591330474746810585477439719103877008793657431 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH4)) = q11EdgeS001G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 3 2 q11EdgeS001G033082P05LogH4 q11EdgeS001G033082P05LogH3 q11EdgeS001G033082P05LogH4_exact hBridge32
theorem q11EdgeS001G033082P05LogH2_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 2 4 = q11EdgeS001G033082P05LogH2 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH2 = N3.frac (526202924422782508985510104957202777560231126938691037802216128815527093536) (2619664097399195430252292165126528985289078905316740177963138806880362172355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH3 = N3.frac (13228358663216422281544950943328298829964726809333) (92163591330474746810585477439719103877008793657431) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92163591330474746810585477439719103877008793657431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523932819479839086050458433025305797057815781063348035592627761376072434471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (13228358663216422281544950943328298829964726809333 : Int) * (523932819479839086050458433025305797057815781063348035592627761376072434471 : Int) = (454020988588684587010334386379396100483069175068600441917673487890931813 : Int) * 5684813405340855427985841 * 92163591330474746810585477439719103877008793657431 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH3) = N3.frac (454020988588684587010334386379396100483069175068600441917673487890931813) (523932819479839086050458433025305797057815781063348035592627761376072434471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523932819479839086050458433025305797057815781063348035592627761376072434471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2619664097399195430252292165126528985289078905316740177963138806880362172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 523932819479839086050458433025305797057815781063348035592627761376072434471 + (454020988588684587010334386379396100483069175068600441917673487890931813 : Int) * 5) * (2619664097399195430252292165126528985289078905316740177963138806880362172355 : Int) = (526202924422782508985510104957202777560231126938691037802216128815527093536 : Int) * 5 * 523932819479839086050458433025305797057815781063348035592627761376072434471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH3)) = N3.frac (526202924422782508985510104957202777560231126938691037802216128815527093536) (2619664097399195430252292165126528985289078905316740177963138806880362172355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2619664097399195430252292165126528985289078905316740177963138806880362172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2619664097399195430252292165126528985289078905316740177963138806880362172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (526202924422782508985510104957202777560231126938691037802216128815527093536 : Int) * 2619664097399195430252292165126528985289078905316740177963138806880362172355 = (526202924422782508985510104957202777560231126938691037802216128815527093536 : Int) * 2619664097399195430252292165126528985289078905316740177963138806880362172355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH3)) = q11EdgeS001G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 2 3 q11EdgeS001G033082P05LogH3 q11EdgeS001G033082P05LogH2 q11EdgeS001G033082P05LogH3_exact hBridge32
theorem q11EdgeS001G033082P05LogH1_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 1 5 = q11EdgeS001G033082P05LogH1 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH1 = N3.frac (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881) (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH2 = N3.frac (526202924422782508985510104957202777560231126938691037802216128815527093536) (2619664097399195430252292165126528985289078905316740177963138806880362172355) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2619664097399195430252292165126528985289078905316740177963138806880362172355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (526202924422782508985510104957202777560231126938691037802216128815527093536 : Int) * (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) = (18060227880652222678778422122709743074998076112486439674392292835229778749817106176661831370705696 : Int) * 5684813405340855427985841 * 2619664097399195430252292165126528985289078905316740177963138806880362172355 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH2) = N3.frac (18060227880652222678778422122709743074998076112486439674392292835229778749817106176661831370705696) (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 + (18060227880652222678778422122709743074998076112486439674392292835229778749817106176661831370705696 : Int) * 3) * (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) = (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881 : Int) * 3 * 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH2)) = N3.frac (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881) (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881 : Int) * 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 = (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881 : Int) * 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH2)) = q11EdgeS001G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 1 4 q11EdgeS001G033082P05LogH2 q11EdgeS001G033082P05LogH1 q11EdgeS001G033082P05LogH2_exact hBridge32
theorem q11EdgeS001G033082P05LogH0_exact : hsum (q11EdgeS001G033082P05LogY ^ 2) 0 6 = q11EdgeS001G033082P05LogH0 := by
  have hBridge1 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt2 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge6 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge8 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P05LogH0 = N3.frac (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996) (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P05LogH1 = N3.frac (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881) (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555) := rfl
  have hInt19 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34321793061989083312561 : Int) * (4982160754009018404415817639978369570581901765351292607901638281479640188990303615997146579684580881 : Int) * (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) = (170996690400661027866386751018758612579106568821476675351687792766286424365968821098418987656837725900357363145314407746241 : Int) * 5684813405340855427985841 * 14892301578385098545211117653566979482520711067716418504681737965933231230721459529461454244941625555 := rfl
  have hBridge23 : ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH1) = N3.frac (170996690400661027866386751018758612579106568821476675351687792766286424365968821098418987656837725900357363145314407746241) (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 + (170996690400661027866386751018758612579106568821476675351687792766286424365968821098418987656837725900357363145314407746241 : Int) * 1) * (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) = (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996 : Int) * 1 * 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH1)) = N3.frac (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996) (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996 : Int) * 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 = (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996 : Int) * 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P05LogY ^ 2) * q11EdgeS001G033082P05LogH1)) = q11EdgeS001G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 0 5 q11EdgeS001G033082P05LogH1 q11EdgeS001G033082P05LogH0 q11EdgeS001G033082P05LogH1_exact hBridge32
theorem q11EdgeS001G033082P05LogP0_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P05LogP0 := by
  have hBridge1 : q11EdgeS001G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P05LogP1_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P05LogP1 := by
  have hBridge1 : q11EdgeS001G033082P05LogP1 = N3.frac (34321793061989083312561) (5684813405340855427985841) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34321793061989083312561 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 1 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP0 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34321793061989083312561 : Int) * 5684813405340855427985841 = (34321793061989083312561 : Int) * 5684813405340855427985841 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP0 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 0 q11EdgeS001G033082P05LogP0 q11EdgeS001G033082P05LogP1 q11EdgeS001G033082P05LogP0_exact hBridge19
theorem q11EdgeS001G033082P05LogP2_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P05LogP2 := by
  have hBridge1 : q11EdgeS001G033082P05LogP2 = N3.frac (1177985478990001975269592333677628640820378721) (32317103453543093037478024556784620839990096477281) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP1 = N3.frac (34321793061989083312561) (5684813405340855427985841) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32317103453543093037478024556784620839990096477281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34321793061989083312561 : Int) * (34321793061989083312561 : Int) * (32317103453543093037478024556784620839990096477281 : Int) = (1177985478990001975269592333677628640820378721 : Int) * 5684813405340855427985841 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP1 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (1177985478990001975269592333677628640820378721) (32317103453543093037478024556784620839990096477281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32317103453543093037478024556784620839990096477281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32317103453543093037478024556784620839990096477281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1177985478990001975269592333677628640820378721 : Int) * 32317103453543093037478024556784620839990096477281 = (1177985478990001975269592333677628640820378721 : Int) * 32317103453543093037478024556784620839990096477281 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP1 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 1 q11EdgeS001G033082P05LogP1 q11EdgeS001G033082P05LogP2 q11EdgeS001G033082P05LogP1_exact hBridge19
theorem q11EdgeS001G033082P05LogP3_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P05LogP3 := by
  have hBridge1 : q11EdgeS001G033082P05LogP3 = N3.frac (40430573839922936862892375184615212881853655109371683230961236414481) (183716702934489030173537372619263071695597741411823337155856487755246178321) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP2 = N3.frac (1177985478990001975269592333677628640820378721) (32317103453543093037478024556784620839990096477281) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (32317103453543093037478024556784620839990096477281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183716702934489030173537372619263071695597741411823337155856487755246178321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1177985478990001975269592333677628640820378721 : Int) * (34321793061989083312561 : Int) * (183716702934489030173537372619263071695597741411823337155856487755246178321 : Int) = (40430573839922936862892375184615212881853655109371683230961236414481 : Int) * 32317103453543093037478024556784620839990096477281 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP2 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (40430573839922936862892375184615212881853655109371683230961236414481) (183716702934489030173537372619263071695597741411823337155856487755246178321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183716702934489030173537372619263071695597741411823337155856487755246178321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183716702934489030173537372619263071695597741411823337155856487755246178321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40430573839922936862892375184615212881853655109371683230961236414481 : Int) * 183716702934489030173537372619263071695597741411823337155856487755246178321 = (40430573839922936862892375184615212881853655109371683230961236414481 : Int) * 183716702934489030173537372619263071695597741411823337155856487755246178321 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP2 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 2 q11EdgeS001G033082P05LogP2 q11EdgeS001G033082P05LogP3 q11EdgeS001G033082P05LogP2_exact hBridge19
theorem q11EdgeS001G033082P05LogP4_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P05LogP4 := by
  have hBridge1 : q11EdgeS001G033082P05LogP4 = N3.frac (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841) (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP3 = N3.frac (40430573839922936862892375184615212881853655109371683230961236414481) (183716702934489030173537372619263071695597741411823337155856487755246178321) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (183716702934489030173537372619263071695597741411823337155856487755246178321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40430573839922936862892375184615212881853655109371683230961236414481 : Int) * (34321793061989083312561 : Int) * (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 : Int) = (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841 : Int) * 183716702934489030173537372619263071695597741411823337155856487755246178321 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP3 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841) (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841 : Int) * 1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 = (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841 : Int) * 1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP3 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 3 q11EdgeS001G033082P05LogP3 q11EdgeS001G033082P05LogP4 q11EdgeS001G033082P05LogP3_exact hBridge19
theorem q11EdgeS001G033082P05LogP5_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P05LogP5 := by
  have hBridge1 : q11EdgeS001G033082P05LogP5 = N3.frac (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801) (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP4 = N3.frac (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841) (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1387649788711304385097893719142448255370671041431658245907898391535966020665360125869595841 : Int) * (34321793061989083312561 : Int) * (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 : Int) = (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801 : Int) * 1044395175627006910962857601678723236436517399554138440588069935273239592803842616351842245749152961 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP4 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801) (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801 : Int) * 5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 = (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801 : Int) * 5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP4 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 4 q11EdgeS001G033082P05LogP4 q11EdgeS001G033082P05LogP5 q11EdgeS001G033082P05LogP4_exact hBridge19
theorem q11EdgeS001G033082P05LogP6_exact : (q11EdgeS001G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P05LogP6 := by
  have hBridge1 : q11EdgeS001G033082P05LogP6 = N3.frac (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361) (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041) := rfl
  have hBridge2 : q11EdgeS001G033082P05LogP5 = N3.frac (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801) (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201) := rfl
  have hBridge3 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hInt4 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge8 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge10 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge9.trans hBridge8
  have hInt11 : (5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47626628890662264226404909139898553325725982229372290062709798873470034564018336807628012901069363066130548658801 : Int) * (34321793061989083312561 : Int) * (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 : Int) = (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361 : Int) * 5937191694877725932043985368832856286850230170968052521030624268596406878249231937085390690726826399746625183801560051225201 * 5684813405340855427985841 := rfl
  have hBridge15 : (q11EdgeS001G033082P05LogP5 * (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361) (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361 : Int) * 33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 = (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361 : Int) * 33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 := rfl
  have hBridge19 : (q11EdgeS001G033082P05LogP5 * (q11EdgeS001G033082P05LogY ^ 2)) = q11EdgeS001G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05LogY ^ 2) 5 q11EdgeS001G033082P05LogP5 q11EdgeS001G033082P05LogP6 q11EdgeS001G033082P05LogP5_exact hBridge19
def q11EdgeS001G033082P05LogPositive : QI := ⟨((466667456799 : Rat) / 549755813888), ((14583358025 : Rat) / 17179869184)⟩
theorem q11EdgeS001G033082P05LogPositive_exact : logPos q11EdgeS001G033082P05LogArgument q11EdgeS001G033082P05LogK = q11EdgeS001G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P05LogArgument q11EdgeS001G033082P05LogK q11EdgeS001G033082P05LogDown q11EdgeS001G033082P05LogUp q11EdgeS001G033082P05LogY q11EdgeS001G033082P05LogH0 q11EdgeS001G033082P05LogP6 q11EdgeS001G033082P05LogPositive
    q11EdgeS001G033082P05LogDown_exact q11EdgeS001G033082P05LogUp_exact q11EdgeS001G033082P05LogY_exact q11EdgeS001G033082P05LogH0_exact q11EdgeS001G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05LogDown = N3.frac (1284773045945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P05LogUp = N3.frac (642386522973) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082P05LogY = N3.frac (185261418169) (2384284673721) := rfl
  have hBridge7 : q11EdgeS001G033082P05LogH0 = N3.frac (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996) (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755) := rfl
  have hBridge8 : q11EdgeS001G033082P05LogP6 = N3.frac (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361) (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1284773045945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284773045944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2384284673721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384284673720 rfl
  have hInt15 : (0 : Int) * 2384284673721 ≤ (185261418169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185261418169 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G033082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185261418169 : Int) * (84830952339583049318123215158450227888036092340032595956714293104233569688290201998056767725798621574139272021056448471512996 : Int) * (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) = (15715902535058004190828975273736407262738800215171476498627465278042648458269934094987474171049681560930400710138180473434970036074024324 : Int) * 2384284673721 * 84659955649182388290256828407431469275456985771211119281362605311467283263924233176958348738141783848238914657911134063766755 := rfl
  have hBridge21 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0) = N3.frac (15715902535058004190828975273736407262738800215171476498627465278042648458269934094987474171049681560930400710138180473434970036074024324) (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15715902535058004190828975273736407262738800215171476498627465278042648458269934094987474171049681560930400710138180473434970036074024324 : Int) * (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) = (31431805070116008381657950547472814525477600430342952997254930556085296916539868189974948342099363121860801420276360946869940072148048648 : Int) * 1 * 201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) = N3.frac (31431805070116008381657950547472814525477600430342952997254930556085296916539868189974948342099363121860801420276360946869940072148048648) (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80473963676257125691100468788813549895348826799827202694176141598960212063732448463627880888806558078240520234229762788904028580070877351311763079932938341881561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185261418169 : Int) * (1634631301025460931889662200476238861395003576162379933183605394199096999580560520408158447045975453576056878278437809151784288826499361 : Int) * (80473963676257125691100468788813549895348826799827202694176141598960212063732448463627880888806558078240520234229762788904028580070877351311763079932938341881561 : Int) = (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 2384284673721 * 33751826937119290230591295057390668450172164004534148362957253565026810136839779263625874945903450951825219445163031322703756270970026522475730379041 := rfl
  have hBridge31 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) = N3.frac (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009) (80473963676257125691100468788813549895348826799827202694176141598960212063732448463627880888806558078240520234229762788904028580070877351311763079932938341881561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2384284673721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (185261418169 : Int) * (185261418169 : Int) * (5684813405340855427985841 : Int) = (34321793061989083312561 : Int) * 2384284673721 * 2384284673721 := rfl
  have hBridge36 : (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) = N3.frac (34321793061989083312561) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G033082P05LogY ^ 2) = (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogY) := pow_two q11EdgeS001G033082P05LogY
  have hBridge38 : (q11EdgeS001G033082P05LogY ^ 2) = N3.frac (34321793061989083312561) (5684813405340855427985841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5684813405340855427985841 - (34321793061989083312561 : Int) * 1) * (5684813405340855427985841 : Int) = (5650491612278866344673280 : Int) * 1 * 5684813405340855427985841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2)) = N3.frac (5650491612278866344673280) (5684813405340855427985841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80473963676257125691100468788813549895348826799827202694176141598960212063732448463627880888806558078240520234229762788904028580070877351311763079932938341881561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5684813405340855427985841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79988105912556451321195093518149271513401009447751482602123587020900254191682468668853613380456770075630901632659120362847218187588850926911759799777026249850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5650491612278866344673280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 5684813405340855427985841 * (79988105912556451321195093518149271513401009447751482602123587020900254191682468668853613380456770075630901632659120362847218187588850926911759799777026249850880 : Int) = (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 80473963676257125691100468788813549895348826799827202694176141598960212063732448463627880888806558078240520234229762788904028580070877351311763079932938341881561 * (5650491612278866344673280 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))) = N3.frac (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009) (79988105912556451321195093518149271513401009447751482602123587020900254191682468668853613380456770075630901632659120362847218187588850926911759799777026249850880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79988105912556451321195093518149271513401009447751482602123587020900254191682468668853613380456770075630901632659120362847218187588850926911759799777026249850880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * (39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 : Int) = (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 1 * 79988105912556451321195093518149271513401009447751482602123587020900254191682468668853613380456770075630901632659120362847218187588850926911759799777026249850880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2)))) = N3.frac (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009) (39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G033082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G033082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G033082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642386522973 : Int) * 1099511627776 - (1284773045945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284773045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1284773045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1284773045945 : Int) = (1 : Int) * 1099511627776 * (1284773045945 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) / q11EdgeS001G033082P05LogDown) = N3.frac (1) (1284773045945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((31431805070116008381657950547472814525477600430342952997254930556085296916539868189974948342099363121860801420276360946869940072148048648 : Int) * 39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 - (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355) * (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) = (95906781490031755254147407238021410071283285345517408949615854912008794750837555648179811501278831911559531654626611341750118752101349970771958981992918059825599 : Int) * 201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 * 39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) = N3.frac (95906781490031755254147407238021410071283285345517408949615854912008794750837555648179811501278831911559531654626611341750118752101349970771958981992918059825599) (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G033082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((95906781490031755254147407238021410071283285345517408949615854912008794750837555648179811501278831911559531654626611341750118752101349970771958981992918059825599 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776) * (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Int) = (249300939176319351627489183007727337982237245605155723046361974880236581670462618341686954558188510363937792657252175985074473333682510921387865303686891034774714012963520320971 : Int) * 615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogK : Rat) * L2.lo)) = N3.frac (249300939176319351627489183007727337982237245605155723046361974880236581670462618341686954558188510363937792657252175985074473333682510921387865303686891034774714012963520320971) (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((31431805070116008381657950547472814525477600430342952997254930556085296916539868189974948342099363121860801420276360946869940072148048648 : Int) * 39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 + (302834113011414436218783136290581198649228188210669109047782198389802996081487440174748100617394101273463319772870399777328924324770372406632290009 : Int) * 201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355) * (3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880 : Int) = (479533907450205412724140794013284742959405176232179025889063717602837332212739807902295606572181070765292736964729170059995615802072458508205809547315211671789381 : Int) * 201853434732245161405054533162705024773100595592682243090770851401342273056691874230389259776327315170435228415592812612641206253421945355 * 39994052956278225660597546759074635756700504723875741301061793510450127095841234334426806690228385037815450816329560181423609093794425463455879899888513124925440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) = N3.frac (479533907450205412724140794013284742959405176232179025889063717602837332212739807902295606572181070765292736964729170059995615802072458508205809547315211671789381) (3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284773045945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((479533907450205412724140794013284742959405176232179025889063717602837332212739807902295606572181070765292736964729170059995615802072458508205809547315211671789381 : Int) * 1284773045945 + (1 : Int) * 3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880) * (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) = (95906781490520473373792554099261142731709666168961994658197146632848741520945272607630068917928025687546146507769710768428825257696471257892642474639105330267713 : Int) * 3079542077633423375866011100448746953265938863738432080181758100304659786379775043750864115147585647911789712857376133969617900222170760686102752291415510619258880 * 1284773045945 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) / q11EdgeS001G033082P05LogDown)) = N3.frac (95906781490520473373792554099261142731709666168961994658197146632848741520945272607630068917928025687546146507769710768428825257696471257892642474639105330267713) (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G033082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((95906781490520473373792554099261142731709666168961994658197146632848741520945272607630068917928025687546146507769710768428825257696471257892642474639105330267713 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776) * (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Int) = (249300939176552390587116837692159566707479661530913290976218503874600191550025028972633681058663987956757382117707410777908309149191637829649453911804290928811643405996682963509 : Int) * 615908415526684675173202220089749390653187772747686416036351620060931957275955008750172823029517129582357942571475226793923580044434152137220550458283102123851776 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) / q11EdgeS001G033082P05LogDown)) + ((q11EdgeS001G033082P05LogK : Rat) * L2.hi)) = N3.frac (249300939176552390587116837692159566707479661530913290976218503874600191550025028972633681058663987956757382117707410777908309149191637829649453911804290928811643405996682963509) (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (933334913598 : Int) * 293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 ≤ (249300939176319351627489183007727337982237245605155723046361974880236581670462618341686954558188510363937792657252175985074473333682510921387865303686891034774714012963520320971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116813309377013279150697368587618679617081161531343344452119782479170129951510556402357697860098598109441567040606734987265047477940920907476165237414581614397393818078198890496 rfl
  have hInt114 : (249300939176319351627489183007727337982237245605155723046361974880236581670462618341686954558188510363937792657252175985074473333682510921387865303686891034774714012963520320971 : Int) * 1099511627776 < ((933334913598 : Int)+1) * 293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176874709196120511424903360443824625709947004642442063585233551976764374212210055527618204234512154750798388180319181109385829542148301112301395215181654673602606181921801109503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogK : Rat) * L2.lo))) = N3.frac (933334913598) 1099511627776 := root129_rdn_cert (933334913598 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((933334913600 : Int)-1) * 293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 < (249300939176552390587116837692159566707479661530913290976218503874600191550025028972633681058663987956757382117707410777908309149191637829649453911804290928811643405996682963509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79354336639307637520408051603009569018582475865004721148839475920337053202552398948850201817568782414390400868681776290982723545113211814519129186092498117069724864388198825983 rfl
  have hInt118 : (249300939176552390587116837692159566707479661530913290976218503874600191550025028972633681058663987956757382117707410777908309149191637829649453911804290928811643405996682963509 : Int) * 1099511627776 ≤ (933334913600 : Int) * 293688018573133790575600729031443305327028166173785408037353334455934504163720611929975902094610752860239955220925916096650877020089222019777560452596236288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214333681933826153055192677428433736308445690308780686888513858535597450961168212981125700277041970445849554352244139805668153474976010205258431266503738170930275135611801174016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) / q11EdgeS001G033082P05LogDown)) + ((q11EdgeS001G033082P05LogK : Rat) * L2.hi))) = N3.frac (933334913600) 1099511627776 := root129_rup_cert (933334913600 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G033082P05LogPositive.lo = N3.frac (466667456799) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G033082P05LogPositive.hi = N3.frac (14583358025) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (933334913598 : Int) * 549755813888 = (466667456799 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogK : Rat) * L2.lo))) = q11EdgeS001G033082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (933334913600 : Int) * 17179869184 = (14583358025 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G033082P05LogY * q11EdgeS001G033082P05LogP6) / ((1 : Rat) - (q11EdgeS001G033082P05LogY ^ 2))))) + ((q11EdgeS001G033082P05LogUp - q11EdgeS001G033082P05LogDown) / q11EdgeS001G033082P05LogDown)) + ((q11EdgeS001G033082P05LogK : Rat) * L2.hi))) = q11EdgeS001G033082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G033082P05LogValue : QI := ⟨((466667456799 : Rat) / 549755813888), ((14583358025 : Rat) / 17179869184)⟩
theorem q11EdgeS001G033082P05LogValue_exact : logI q11EdgeS001G033082P05LogArgument = q11EdgeS001G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P05LogArgument q11EdgeS001G033082P05LogK q11EdgeS001G033082P05LogPositive q11EdgeS001G033082P05LogValue q11EdgeS001G033082P05LogK_exact q11EdgeS001G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05LogArgument = N3.frac (14699360676315579508365769139878191211993529) (6289872766044980184733568102428051506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6289872766044980184733568102428051506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6289872766044980184733568102428051506249999 rfl
  have hInt7 : (0 : Int) * 6289872766044980184733568102428051506250000 < (14699360676315579508365769139878191211993529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14699360676315579508365769139878191211993528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P05LogPositive.lo = N3.frac (466667456799) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G033082P05LogPositive.hi = N3.frac (14583358025) (17179869184) := rfl
  have hBridge11 : q11EdgeS001G033082P05LogValue.lo = N3.frac (466667456799) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G033082P05LogValue.hi = N3.frac (14583358025) (17179869184) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (466667456799 : Int) * 549755813888 = (466667456799 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G033082P05LogPositive.lo = q11EdgeS001G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14583358025 : Int) * 17179869184 = (14583358025 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS001G033082P05LogPositive.hi = q11EdgeS001G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P05AtanMagnitude : Rat := ((3820337485833500179477 : Rat) / 323082297025000000000)
def q11EdgeS001G033082P05AtanReduced : Rat := ((323082297025000000000 : Rat) / 3820337485833500179477)
def q11EdgeS001G033082P05AtanRatio : Rat := ((323082297025000000000 : Rat) / 3820337485833500179477)
def q11EdgeS001G033082P05AtanDown : Rat := ((23246162389 : Rat) / 274877906944)
def q11EdgeS001G033082P05AtanUp : Rat := ((92984649557 : Rat) / 1099511627776)
def q11EdgeS001G033082P05AtanIndex : Nat := 0
theorem q11EdgeS001G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P05AtanArgument = q11EdgeS001G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P05AtanArgument = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt5 : (0 : Int) * 323082297025000000000 ≤ (3820337485833500179477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3820337485833500179477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P05AtanMagnitude = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hInt8 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3820337485833500179477 : Int) * 323082297025000000000 = (3820337485833500179477 : Int) * 323082297025000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P05AtanArgument = q11EdgeS001G033082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P05AtanMagnitude = q11EdgeS001G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P05AtanMagnitude = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt5 : (1 : Int) * 323082297025000000000 < (3820337485833500179477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497255188808500179476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (323082297025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 323082297025000000000 * (3820337485833500179477 : Int) = (323082297025000000000 : Int) * 1 * (3820337485833500179477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P05AtanMagnitude) = N3.frac (323082297025000000000) (3820337485833500179477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P05AtanReduced = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hInt14 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (323082297025000000000 : Int) * 3820337485833500179477 = (323082297025000000000 : Int) * 3820337485833500179477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P05AtanMagnitude) = q11EdgeS001G033082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P05AtanIndex_exact : atIdx q11EdgeS001G033082P05AtanReduced = q11EdgeS001G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P05AtanReduced = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3820337485833500179477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3820337485833500179476 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (323082297025000000000 : Int) * 8 < (1 : Int) * 3820337485833500179477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1235679109633500179476 rfl
  have hBridge13 : q11EdgeS001G033082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P05AtanIndex]
theorem q11EdgeS001G033082P05AtanRatio_exact : (q11EdgeS001G033082P05AtanReduced - (q11EdgeS001G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P05AtanReduced * ((q11EdgeS001G033082P05AtanIndex : Rat) / 4)) = q11EdgeS001G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P05AtanReduced = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((323082297025000000000 : Int) * 1 - (0 : Int) * 3820337485833500179477) * (3820337485833500179477 : Int) = (323082297025000000000 : Int) * 3820337485833500179477 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P05AtanReduced - ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (323082297025000000000) (3820337485833500179477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323082297025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3820337485833500179477 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P05AtanReduced * ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P05AtanReduced * ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (323082297025000000000 : Int) * 1 * (3820337485833500179477 : Int) = (323082297025000000000 : Int) * 3820337485833500179477 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P05AtanReduced - ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P05AtanReduced * ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (323082297025000000000) (3820337485833500179477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P05AtanRatio = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hInt35 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3820337485833500179477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (323082297025000000000 : Int) * 3820337485833500179477 = (323082297025000000000 : Int) * 3820337485833500179477 := rfl
  have hBridge38 : ((q11EdgeS001G033082P05AtanReduced - ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P05AtanReduced * ((q11EdgeS001G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P05AtanDown_exact : rdn q11EdgeS001G033082P05AtanRatio = q11EdgeS001G033082P05AtanDown := by
  have hBridge1 : q11EdgeS001G033082P05AtanRatio = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hInt2 : 0 < (3820337485833500179477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92984649556 : Int) * 3820337485833500179477 ≤ (323082297025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688743412868051637788 rfl
  have hInt4 : (323082297025000000000 : Int) * 1099511627776 < ((92984649556 : Int)+1) * 3820337485833500179477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2131594072965448541688 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P05AtanRatio) = N3.frac (92984649556) 1099511627776 := root129_rdn_cert (92984649556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92984649556 : Int) * 274877906944 = (23246162389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P05AtanRatio) = q11EdgeS001G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P05AtanUp_exact : rup q11EdgeS001G033082P05AtanRatio = q11EdgeS001G033082P05AtanUp := by
  have hBridge1 : q11EdgeS001G033082P05AtanRatio = N3.frac (323082297025000000000) (3820337485833500179477) := rfl
  have hInt2 : 0 < (3820337485833500179477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92984649557 : Int)-1) * 3820337485833500179477 < (323082297025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688743412868051637787 rfl
  have hInt4 : (323082297025000000000 : Int) * 1099511627776 ≤ (92984649557 : Int) * 3820337485833500179477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2131594072965448541689 rfl
  have hBridge5 : (rup q11EdgeS001G033082P05AtanRatio) = N3.frac (92984649557) 1099511627776 := root129_rup_cert (92984649557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P05AtanUp = N3.frac (92984649557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92984649557 : Int) * 1099511627776 = (92984649557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P05AtanRatio) = q11EdgeS001G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P05AtanH0 : Rat := ((8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G033082P05AtanH1 : Rat := ((37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G033082P05AtanH2 : Rat := ((297413235003898314899387499901179395883350877576619905060046386704061133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G033082P05AtanH3 : Rat := ((562064552801139811599785739510148474146386508175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G033082P05AtanH4 : Rat := ((826273044392715733924607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P05AtanP1 : Rat := ((540384065815758187321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G033082P05AtanP2 : Rat := ((292014938587569676308568299911243725157041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G033082P05AtanP3 : Rat := ((157800219792889837127207307404441418402423445372408292220077161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G033082P05AtanP4 : Rat := ((85272724358302089541091406452050211909899740162142513300060425124598876660111875681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G033082P05AtanP5 : Rat := ((46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G033082P05AtanP6 : Rat := ((24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G033082P05AtanH6_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 6 0 = q11EdgeS001G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P05AtanH5_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 5 1 = q11EdgeS001G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-540384065815758187321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH6)) = q11EdgeS001G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 5 0 q11EdgeS001G033082P05AtanH6 q11EdgeS001G033082P05AtanH5 q11EdgeS001G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ceda77c296c767a0 : q11EdgeS001G033082P05AtanH4 = N3.frac (826273044392715733924607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanH4_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 4 2 = q11EdgeS001G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH4 = N3.frac (826273044392715733924607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ceda77c296c767a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-540384065815758187321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-540384065815758187321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH5) = N3.frac (-540384065815758187321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-540384065815758187321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826273044392715733924607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH5)) = N3.frac (826273044392715733924607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826273044392715733924607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826273044392715733924607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH5)) = q11EdgeS001G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 4 1 q11EdgeS001G033082P05AtanH5 q11EdgeS001G033082P05AtanH4 q11EdgeS001G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08bef3fbbe3ce3ec : q11EdgeS001G033082P05AtanH3 = N3.frac (562064552801139811599785739510148474146386508175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanH3_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 3 3 = q11EdgeS001G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH3 = N3.frac (562064552801139811599785739510148474146386508175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_08bef3fbbe3ce3ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH4 = N3.frac (826273044392715733924607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ceda77c296c767a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-540384065815758187321 : Int) * (826273044392715733924607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-446504787202900185613643484550228551597307847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH4) = N3.frac (-446504787202900185613643484550228551597307847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-446504787202900185613643484550228551597307847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562064552801139811599785739510148474146386508175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH4)) = N3.frac (562064552801139811599785739510148474146386508175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562064552801139811599785739510148474146386508175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562064552801139811599785739510148474146386508175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH4)) = q11EdgeS001G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 3 2 q11EdgeS001G033082P05AtanH4 q11EdgeS001G033082P05AtanH3 q11EdgeS001G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aeb6f9fc8bbaaf9a : q11EdgeS001G033082P05AtanH2 = N3.frac (297413235003898314899387499901179395883350877576619905060046386704061133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanH2_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 2 4 = q11EdgeS001G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH2 = N3.frac (297413235003898314899387499901179395883350877576619905060046386704061133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aeb6f9fc8bbaaf9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH3 = N3.frac (562064552801139811599785739510148474146386508175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_08bef3fbbe3ce3ec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-540384065815758187321 : Int) * (562064552801139811599785739510148474146386508175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-303730728293595828776072676738853805187555956101992522086088747849175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH3) = N3.frac (-303730728293595828776072676738853805187555956101992522086088747849175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-303730728293595828776072676738853805187555956101992522086088747849175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297413235003898314899387499901179395883350877576619905060046386704061133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH3)) = N3.frac (297413235003898314899387499901179395883350877576619905060046386704061133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297413235003898314899387499901179395883350877576619905060046386704061133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297413235003898314899387499901179395883350877576619905060046386704061133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH3)) = q11EdgeS001G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 2 3 q11EdgeS001G033082P05AtanH3 q11EdgeS001G033082P05AtanH2 q11EdgeS001G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dc89a34b22a6a63 : q11EdgeS001G033082P05AtanH1 = N3.frac (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanH1_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 1 5 = q11EdgeS001G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH1 = N3.frac (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dc89a34b22a6a63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH2 = N3.frac (297413235003898314899387499901179395883350877576619905060046386704061133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aeb6f9fc8bbaaf9a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-540384065815758187321 : Int) * (297413235003898314899387499901179395883350877576619905060046386704061133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-160717373158824143724035758937717213654241583662007374711579974577693063136926350525249494693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH2) = N3.frac (-160717373158824143724035758937717213654241583662007374711579974577693063136926350525249494693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-160717373158824143724035758937717213654241583662007374711579974577693063136926350525249494693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH2)) = N3.frac (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH2)) = q11EdgeS001G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 1 4 q11EdgeS001G033082P05AtanH2 q11EdgeS001G033082P05AtanH1 q11EdgeS001G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b4564e772244e29 : q11EdgeS001G033082P05AtanH0 = N3.frac (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanH0_exact : hsum (-q11EdgeS001G033082P05AtanDown ^ 2) 0 6 = q11EdgeS001G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge8 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (-540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P05AtanH0 = N3.frac (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7b4564e772244e29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P05AtanH1 = N3.frac (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dc89a34b22a6a63
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-540384065815758187321 : Int) * (37483707469502478730516840562867591202576894331284494537044295529491273356489535979743934013787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-20255598244218254243364699793242052093835572174966745653204689228380803284627234633275792024202306488987318942594627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH1) = N3.frac (-20255598244218254243364699793242052093835572174966745653204689228380803284627234633275792024202306488987318942594627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-20255598244218254243364699793242052093835572174966745653204689228380803284627234633275792024202306488987318942594627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH1)) = N3.frac (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P05AtanDown ^ 2)) * q11EdgeS001G033082P05AtanH1)) = q11EdgeS001G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P05AtanDown ^ 2) 0 5 q11EdgeS001G033082P05AtanH1 q11EdgeS001G033082P05AtanH0 q11EdgeS001G033082P05AtanH1_exact hBridge33
theorem q11EdgeS001G033082P05AtanP0_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a1c07b02788971b : q11EdgeS001G033082P05AtanP1 = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP1_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP1 = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4a1c07b02788971b
  have hBridge2 : q11EdgeS001G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP0 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540384065815758187321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (540384065815758187321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP0 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 0 q11EdgeS001G033082P05AtanP0 q11EdgeS001G033082P05AtanP1 q11EdgeS001G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d4fd95d9b51c6e7 : q11EdgeS001G033082P05AtanP2 = N3.frac (292014938587569676308568299911243725157041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP2_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP2 = N3.frac (292014938587569676308568299911243725157041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d4fd95d9b51c6e7
  have hBridge2 : q11EdgeS001G033082P05AtanP1 = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4a1c07b02788971b
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540384065815758187321 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (292014938587569676308568299911243725157041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP1 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (292014938587569676308568299911243725157041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292014938587569676308568299911243725157041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (292014938587569676308568299911243725157041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP1 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 1 q11EdgeS001G033082P05AtanP1 q11EdgeS001G033082P05AtanP2 q11EdgeS001G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e425e90ee619120d : q11EdgeS001G033082P05AtanP3 = N3.frac (157800219792889837127207307404441418402423445372408292220077161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP3_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP3 = N3.frac (157800219792889837127207307404441418402423445372408292220077161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e425e90ee619120d
  have hBridge2 : q11EdgeS001G033082P05AtanP2 = N3.frac (292014938587569676308568299911243725157041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0d4fd95d9b51c6e7
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292014938587569676308568299911243725157041 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (157800219792889837127207307404441418402423445372408292220077161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP2 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (157800219792889837127207307404441418402423445372408292220077161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157800219792889837127207307404441418402423445372408292220077161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (157800219792889837127207307404441418402423445372408292220077161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP2 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 2 q11EdgeS001G033082P05AtanP2 q11EdgeS001G033082P05AtanP3 q11EdgeS001G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_be65b5ea159b2f74 : q11EdgeS001G033082P05AtanP4 = N3.frac (85272724358302089541091406452050211909899740162142513300060425124598876660111875681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP4_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP4 = N3.frac (85272724358302089541091406452050211909899740162142513300060425124598876660111875681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be65b5ea159b2f74
  have hBridge2 : q11EdgeS001G033082P05AtanP3 = N3.frac (157800219792889837127207307404441418402423445372408292220077161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e425e90ee619120d
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157800219792889837127207307404441418402423445372408292220077161 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (85272724358302089541091406452050211909899740162142513300060425124598876660111875681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP3 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (85272724358302089541091406452050211909899740162142513300060425124598876660111875681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85272724358302089541091406452050211909899740162142513300060425124598876660111875681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (85272724358302089541091406452050211909899740162142513300060425124598876660111875681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP3 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 3 q11EdgeS001G033082P05AtanP3 q11EdgeS001G033082P05AtanP4 q11EdgeS001G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_efe9f9ce5d5789fc : q11EdgeS001G033082P05AtanP5 = N3.frac (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP5_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP5 = N3.frac (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_efe9f9ce5d5789fc
  have hBridge2 : q11EdgeS001G033082P05AtanP4 = N3.frac (85272724358302089541091406452050211909899740162142513300060425124598876660111875681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_be65b5ea159b2f74
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85272724358302089541091406452050211909899740162142513300060425124598876660111875681 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP4 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP4 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 4 q11EdgeS001G033082P05AtanP4 q11EdgeS001G033082P05AtanP5 q11EdgeS001G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46f7debcfc2ccc7c : q11EdgeS001G033082P05AtanP6 = N3.frac (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanP6_exact : (q11EdgeS001G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P05AtanP6 = N3.frac (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46f7debcfc2ccc7c
  have hBridge2 : q11EdgeS001G033082P05AtanP5 = N3.frac (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_efe9f9ce5d5789fc
  have hBridge3 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23246162389 : Int) * (23246162389 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540384065815758187321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P05AtanDown ^ 2) = (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanDown) := pow_two q11EdgeS001G033082P05AtanDown
  have hBridge10 : (q11EdgeS001G033082P05AtanDown ^ 2) = N3.frac (540384065815758187321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46080021491925722694660754236493479567277960102956067855921496551787298623436303926759141595597862440601 : Int) * (540384065815758187321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P05AtanP5 * (q11EdgeS001G033082P05AtanDown ^ 2)) = N3.frac (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P05AtanP5 * (q11EdgeS001G033082P05AtanDown ^ 2)) = q11EdgeS001G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P05AtanDown ^ 2) 5 q11EdgeS001G033082P05AtanP5 q11EdgeS001G033082P05AtanP6 q11EdgeS001G033082P05AtanP5_exact hBridge19
def q11EdgeS001G033082P05AtanSeries : QI := ⟨((194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Rat) / (45045 * 2 ^ 494)), ((194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G033082P05AtanShifted : QI := ⟨((194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Rat) / (45045 * 2 ^ 494)), ((194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G033082P05AtanPositive : QI := ⟨((65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G033082P05AtanValue : QI := ⟨((204293112907 : Rat) / 137438953472), ((817172451629 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0e4c8b03250bda07 : q11EdgeS001G033082P05AtanSeries.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5a57476d1225400 : q11EdgeS001G033082P05AtanSeries.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanSeries_exact : atser q11EdgeS001G033082P05AtanRatio = q11EdgeS001G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P05AtanRatio q11EdgeS001G033082P05AtanDown q11EdgeS001G033082P05AtanUp q11EdgeS001G033082P05AtanH0 q11EdgeS001G033082P05AtanP6 q11EdgeS001G033082P05AtanSeries
    q11EdgeS001G033082P05AtanDown_exact q11EdgeS001G033082P05AtanUp_exact q11EdgeS001G033082P05AtanH0_exact q11EdgeS001G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05AtanDown = N3.frac (23246162389) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G033082P05AtanUp = N3.frac (92984649557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P05AtanH0 = N3.frac (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7b4564e772244e29
  have hBridge7 : q11EdgeS001G033082P05AtanP6 = N3.frac (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_46f7debcfc2ccc7c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23246162389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23246162389 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23246162389 : Int) * (8512741368662461150165814921894109312568745463585206548374347601128583317855237438401126243799312236973198055208225213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (197888568231485687625158247950869816542490215772508797561616268297767647476379252687224965183848416587193811832029390509882113857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) = N3.frac (197888568231485687625158247950869816542490215772508797561616268297767647476379252687224965183848416587193811832029390509882113857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23246162389 : Int) * (24900909366684341511769581753251686275560697304381838664140693075382698468664972912323285070736830705153673320871980793819921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) = N3.frac (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat)) = N3.frac (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((197888568231485687625158247950869816542490215772508797561616268297767647476379252687224965183848416587193811832029390509882113857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) - ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat))) = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((197888568231485687625158247950869816542490215772508797561616268297767647476379252687224965183848416587193811832029390509882113857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (578850582771715349286129452186700027949766571563734782849013382373354026923607588356153344020287718455203669216846968613227011189151269 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194376487127563627615647854230996119186077407290185254401801560432646826616750680668123102482909469681524578246583103549114997312666354958413075708525261 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) + ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat))) = N3.frac (194376487127563627615647854230996119186077407290185254401801560432646826616750680668123102482909469681524578246583103549114997312666354958413075708525261) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92984649557 : Int) * 274877906944 - (23246162389 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G033082P05AtanUp - q11EdgeS001G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((194376487127563627615647854230996119186077407290185254401801560432646826616750680668123102482909469681524578246583103549114997312666354958413075708525261 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) + ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P05AtanUp - q11EdgeS001G033082P05AtanDown)) = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P05AtanSeries.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e4c8b03250bda07
  have hBridge52 : q11EdgeS001G033082P05AtanSeries.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5a57476d1225400
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) - ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat))) = q11EdgeS001G033082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanH0) + ((q11EdgeS001G033082P05AtanDown * q11EdgeS001G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P05AtanUp - q11EdgeS001G033082P05AtanDown)) = q11EdgeS001G033082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_da01a7943f69a310 : q11EdgeS001G033082P05AtanShifted.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c9f294534a6cf08 : q11EdgeS001G033082P05AtanShifted.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanShifted_exact : atanS q11EdgeS001G033082P05AtanReduced = q11EdgeS001G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P05AtanReduced q11EdgeS001G033082P05AtanRatio q11EdgeS001G033082P05AtanIndex q11EdgeS001G033082P05AtanSeries q11EdgeS001G033082P05AtanShifted
    q11EdgeS001G033082P05AtanIndex_exact q11EdgeS001G033082P05AtanRatio_exact q11EdgeS001G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05AtanSeries.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e4c8b03250bda07
  have hBridge5 : q11EdgeS001G033082P05AtanSeries.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f5a57476d1225400
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P05AtanSeries.lo) = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P05AtanSeries.hi) = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P05AtanShifted.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da01a7943f69a310
  have hBridge17 : q11EdgeS001G033082P05AtanShifted.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c9f294534a6cf08
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P05AtanSeries.lo) = q11EdgeS001G033082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P05AtanSeries.hi) = q11EdgeS001G033082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_24b27b5488cf041f : q11EdgeS001G033082P05AtanPositive.lo = N3.frac (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a08d1d70df0316c9 : q11EdgeS001G033082P05AtanPositive.hi = N3.frac (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P05AtanPositive_exact : atanP q11EdgeS001G033082P05AtanMagnitude = q11EdgeS001G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P05AtanMagnitude q11EdgeS001G033082P05AtanReduced q11EdgeS001G033082P05AtanShifted q11EdgeS001G033082P05AtanPositive
    q11EdgeS001G033082P05AtanReduced_exact q11EdgeS001G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05AtanMagnitude = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt7 : (1 : Int) * 323082297025000000000 < (3820337485833500179477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3497255188808500179476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P05AtanShifted.lo = N3.frac (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da01a7943f69a310
  have hBridge24 : q11EdgeS001G033082P05AtanShifted.hi = N3.frac (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c9f294534a6cf08
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (194376487129659016437145173423622953805361577802182680007699815922271129082164562059039455088108079337806272954466914607403269951707383190756176328014541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P05AtanShifted.hi) = N3.frac (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (194376487127559616181109246243625566308973753458991562519460623750601682954010833324716521882322161538850517652694208987687324563173865295225534890231091 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P05AtanShifted.lo) = N3.frac (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P05AtanPositive.lo = N3.frac (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24b27b5488cf041f
  have hBridge46 : q11EdgeS001G033082P05AtanPositive.hi = N3.frac (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08d1d70df0316c9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P05AtanShifted.hi) = q11EdgeS001G033082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P05AtanShifted.lo) = q11EdgeS001G033082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P05AtanValue_exact : atanI q11EdgeS001G033082P05AtanArgument = q11EdgeS001G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P05AtanArgument q11EdgeS001G033082P05AtanMagnitude q11EdgeS001G033082P05AtanPositive q11EdgeS001G033082P05AtanValue
    q11EdgeS001G033082P05AtanMagnitude_exact q11EdgeS001G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05AtanArgument = N3.frac (3820337485833500179477) (323082297025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (323082297025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323082297024999999999 rfl
  have hInt7 : (0 : Int) * 323082297025000000000 ≤ (3820337485833500179477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3820337485833500179477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P05AtanPositive.lo = N3.frac (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_24b27b5488cf041f
  have hBridge10 : q11EdgeS001G033082P05AtanPositive.hi = N3.frac (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a08d1d70df0316c9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634344903256 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22096430950255067227148678588724888088646380275675126761899340281676938437721333507514838116311846060665511479008558271981883140557731309517307063451384978296052645888 rfl
  have hInt13 : (65318833174796936585829375737769042112157102572911850827451060726553445840057279036732773289489733111037959692148163440593624972608103880245280991433030014465704321063 : Int) * 1099511627776 < ((1634344903256 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21847057627552392167408836166285479487117870766932256203866511357799583429508773479459908262592840139613989806105117143119821254590250194114518242148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P05AtanPositive.lo) = N3.frac (1634344903256) 1099511627776 := root129_rdn_cert (1634344903256 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634344903258 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22180557071492058688155690202086488900274448984948940563576455387522031889898050998208752004579932390989607511999219912222725626171444791695512399146226466087675887615 rfl
  have hInt17 : (65318833174836979468129856562234567665515461137119472502675752804132614463568239656592504325755088926256871115192831555808964918847925452044503224914344148363257978841 : Int) * 1099511627776 ≤ (1634344903258 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21762931506315400706401824552923878675489802057658442402189396251954489977332055988765994374324753809289893773114455502878978768976536711936312906453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G033082P05AtanPositive.hi) = N3.frac (1634344903258) 1099511627776 := root129_rup_cert (1634344903258 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P05AtanValue.lo = N3.frac (204293112907) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G033082P05AtanValue.hi = N3.frac (817172451629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634344903256 : Int) * 137438953472 = (204293112907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P05AtanPositive.lo) = q11EdgeS001G033082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634344903258 : Int) * 549755813888 = (817172451629 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P05AtanPositive.hi) = q11EdgeS001G033082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P05 : EV := ⟨⟨((-753460577889 : Rat) / 1099511627776), ((-753460577887 : Rat) / 1099511627776)⟩, ⟨((466667456799 : Rat) / 1099511627776), ((14583358025 : Rat) / 34359738368)⟩, ⟨((204293112907 : Rat) / 137438953472), ((817172451629 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082P05AtU_exact : edge q11EdgeS001G033082P05U q11EdgeS001G033082Y = q11EdgeS001G033082P05 := by
  refine q11Edge082_exact q11EdgeS001G033082P05U q11EdgeS001G033082Y q11EdgeS001G033082P05LogArgument q11EdgeS001G033082P05AtanArgument q11EdgeS001G033082P05LogValue q11EdgeS001G033082P05AtanValue q11EdgeS001G033082P05
    q11EdgeS001G033082P05LogArgument_exact q11EdgeS001G033082P05AtanArgument_exact q11EdgeS001G033082P05LogValue_exact q11EdgeS001G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P05U = N3.frac (3820337485833500179477) (2507961874918552302500) := rfl
  have hBridge5 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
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
  have hInt17 : 0 < (2507961874918552302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507961874918552302499 rfl
  have hInt18 : (0 : Int) * 2507961874918552302500 ≤ (3820337485833500179477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3820337485833500179477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P05LogValue.lo = N3.frac (466667456799) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G033082P05LogValue.hi = N3.frac (14583358025) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (466667456799 : Int) * (1099511627776 : Int) = (466667456799 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) = N3.frac (466667456799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (14583358025 : Int) * (34359738368 : Int) = (14583358025 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) = N3.frac (14583358025) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P05AtanValue.lo = N3.frac (204293112907) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G033082P05AtanValue.hi = N3.frac (817172451629) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((466667456799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632844170977 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-632844170977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3820337485833500179477 : Int) * (-632844170977 : Int) * (2757533243491846349543167754240000 : Int) = (-2417678309074657902935302774439029 : Int) * 2507961874918552302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2417678309074657902935302774439029) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (204293112907 : Int) * (1077161423239002480290299904 : Int) = (206260900576191360005234375 : Int) * 1003184749967420921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.lo) = N3.frac (206260900576191360005234375) (1077161423239002480290299904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2757533243491846349543167754240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2417678309074657902935302774439029 : Int) * 1077161423239002480290299904 + (206260900576191360005234375 : Int) * 2757533243491846349543167754240000) * (2757533243491846349543167754240000 : Int) = (-1889650403599608021321902774439029 : Int) * 2757533243491846349543167754240000 * 1077161423239002480290299904 := rfl
  have hBridge57 : ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.lo)) = N3.frac (-1889650403599608021321902774439029) (2757533243491846349543167754240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((14583358025 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-19776380343 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-19776380343) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2507961874918552302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86172913859120198423223992320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3820337485833500179477 : Int) * (-19776380343 : Int) * (86172913859120198423223992320000 : Int) = (-75552447158463673920295914820611 : Int) * 2507961874918552302500 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75552447158463673920295914820611) (86172913859120198423223992320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (817172451629 : Int) * (4308645692956009921161199616 : Int) = (825043602305775072199140625 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.hi) = N3.frac (825043602305775072199140625) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86172913859120198423223992320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86172913859120198423223992320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75552447158463673920295914820611 : Int) * 4308645692956009921161199616 + (825043602305775072199140625 : Int) * 86172913859120198423223992320000) * (86172913859120198423223992320000 : Int) = (-59051575112348172476313102320611 : Int) * 86172913859120198423223992320000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.hi)) = N3.frac (-59051575112348172476313102320611) (86172913859120198423223992320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2757533243491846349543167754240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-753460577889 : Int) * 2757533243491846349543167754240000 ≤ (-1889650403599608021321902774439029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114713507198432456273388944490496 rfl
  have hInt80 : (-1889650403599608021321902774439029 : Int) * 1099511627776 < ((-753460577889 : Int)+1) * 2757533243491846349543167754240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2642819736293413893269778809749503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.lo))) = N3.frac (-753460577889) 1099511627776 := root129_rdn_cert (-753460577889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86172913859120198423223992320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-753460577887 : Int)-1) * 86172913859120198423223992320000 < (-59051575112348172476313102320611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70879726125755717922230175268863 rfl
  have hInt84 : (-59051575112348172476313102320611 : Int) * 1099511627776 ≤ (-753460577887 : Int) * 86172913859120198423223992320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15293187733364480500993817051136 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.hi))) = N3.frac (-753460577887) 1099511627776 := root129_rup_cert (-753460577887 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P05.g.lo = N3.frac (-753460577889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-753460577889 : Int) * 1099511627776 = (-753460577889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.lo))) = q11EdgeS001G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P05.g.hi = N3.frac (-753460577887) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-753460577887 : Int) * 1099511627776 = (-753460577887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P05AtanValue.hi))) = q11EdgeS001G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P05.l.lo = N3.frac (466667456799) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (466667456799 : Int) * 1099511627776 = (466667456799 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.lo) = q11EdgeS001G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P05.l.hi = N3.frac (14583358025) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (14583358025 : Int) * 34359738368 = (14583358025 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P05LogValue.hi) = q11EdgeS001G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P05.a.lo = N3.frac (204293112907) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (204293112907 : Int) * 137438953472 = (204293112907 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G033082P05AtanValue.lo = q11EdgeS001G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P05.a.hi = N3.frac (817172451629) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817172451629 : Int) * 549755813888 = (817172451629 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082P05AtanValue.hi = q11EdgeS001G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P05_exact : edge (q11EdgeS001G033082X - pinnedEdge 5) q11EdgeS001G033082Y = q11EdgeS001G033082P05 := by
  rw [q11EdgeS001G033082P05U_exact]
  exact q11EdgeS001G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
