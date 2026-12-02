/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082P05U : Rat := ((953888981731987678813 : Rat) / 628156475095603122500)
def q11EdgeS002G012082P05LogArgument : Rat := ((920249733875221032819687931040043649088969 : Rat) / 394580557204533065866326332031750006250000)
def q11EdgeS002G012082P05AtanArgument : Rat := ((953888981731987678813 : Rat) / 101713049337500000000)
theorem q11EdgeS002G012082P05U_exact : q11EdgeS002G012082X - pinnedEdge 5 = q11EdgeS002G012082P05U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (28 : Int) * 1256312950191206245000) * (628156475095603122500 : Int) = (953888981731987678813 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 5) = N3.frac (953888981731987678813) (628156475095603122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P05U = N3.frac (953888981731987678813) (628156475095603122500) := rfl
  have hInt9 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (953888981731987678813 : Int) * 628156475095603122500 = (953888981731987678813 : Int) * 628156475095603122500 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 5) = q11EdgeS002G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P05LogArgument_exact : q11EdgeS002G012082P05U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P05LogArgument := by
  have hBridge1 : q11EdgeS002G012082P05U = N3.frac (953888981731987678813) (628156475095603122500) := rfl
  have hInt2 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953888981731987678813 : Int) * (953888981731987678813 : Int) * (394580557204533065866326332031750006250000 : Int) = (909904189469688323630781681040043649088969 : Int) * 628156475095603122500 * 628156475095603122500 := rfl
  have hBridge6 : (q11EdgeS002G012082P05U * q11EdgeS002G012082P05U) = N3.frac (909904189469688323630781681040043649088969) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05U ^ 2) = (q11EdgeS002G012082P05U * q11EdgeS002G012082P05U) := pow_two q11EdgeS002G012082P05U
  have hBridge8 : (q11EdgeS002G012082P05U ^ 2) = N3.frac (909904189469688323630781681040043649088969) (394580557204533065866326332031750006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((909904189469688323630781681040043649088969 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 394580557204533065866326332031750006250000) * (394580557204533065866326332031750006250000 : Int) = (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P05U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P05LogArgument = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := rfl
  have hInt23 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 = (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P05U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P05AtanArgument_exact : q11EdgeS002G012082P05U / q11EdgeS002G012082Y = q11EdgeS002G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P05U = N3.frac (953888981731987678813) (628156475095603122500) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (953888981731987678813 : Int) * 251262590038241249 * (101713049337500000000 : Int) = (953888981731987678813 : Int) * 628156475095603122500 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P05U / q11EdgeS002G012082Y) = N3.frac (953888981731987678813) (101713049337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P05AtanArgument = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hInt10 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953888981731987678813 : Int) * 101713049337500000000 = (953888981731987678813 : Int) * 101713049337500000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P05U / q11EdgeS002G012082Y) = q11EdgeS002G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P05LogK : Int := 1
def q11EdgeS002G012082P05LogDown : Rat := ((1282152990535 : Rat) / 1099511627776)
def q11EdgeS002G012082P05LogUp : Rat := ((160269123817 : Rat) / 137438953472)
def q11EdgeS002G012082P05LogY : Rat := ((182641362759 : Rat) / 2381664618311)
theorem q11EdgeS002G012082P05LogK_exact : logRed q11EdgeS002G012082P05LogArgument = q11EdgeS002G012082P05LogK := by
  have hBridge1 : q11EdgeS002G012082P05LogArgument = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := rfl
  have hInt2 : (394580557204533065866326332031750006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-55511514363610412374605211370903417282871 : Int) * 920249733875221032819687931040043649088969 + (129465214104918693889255704934168424146963 : Int) * 394580557204533065866326332031750006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P05LogArgument.num = (920249733875221032819687931040043649088969 : Int) ∧ q11EdgeS002G012082P05LogArgument.den = (394580557204533065866326332031750006250000 : Nat) := N3.canonical hInt2 (-55511514363610412374605211370903417282871) (129465214104918693889255704934168424146963) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 920249733875221032819687931040043649088969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (920249733875221032819687931040043649088969 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 920249733875221032819687931040043649088969 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394580557204533065866326332031750006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394580557204533065866326332031750006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394580557204533065866326332031750006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (789161114409066131732652664063500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (920249733875221032819687931040043649088969 : Int) * 1 * (789161114409066131732652664063500012500000 : Int) = (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (920249733875221032819687931040043649088969) (789161114409066131732652664063500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (789161114409066131732652664063500012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789161114409066131732652664063500012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (920249733875221032819687931040043649088969 : Int) * 3 ≤ (4 : Int) * 789161114409066131732652664063500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395895256010601428471546863133869102733093 rfl
  have hBridge42 : (q11EdgeS002G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (789161114409066131732652664063500012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789161114409066131732652664063500012499999 rfl
  have hInt45 : (2 : Int) * 789161114409066131732652664063500012500000 ≤ (920249733875221032819687931040043649088969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1182426972807530834993758464993130922266907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 920249733875221032819687931040043649088969 : Int) - (Nat.log2 394580557204533065866326332031750006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G012082P05LogDown_exact : rdn (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK) = q11EdgeS002G012082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogArgument = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := rfl
  have hInt10 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789161114409066131732652664063500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920249733875221032819687931040043649088969 : Int) * 1 * (789161114409066131732652664063500012500000 : Int) = (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK) = N3.frac (920249733875221032819687931040043649088969) (789161114409066131732652664063500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (789161114409066131732652664063500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282152990535 : Int) * 789161114409066131732652664063500012500000 ≤ (920249733875221032819687931040043649088969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57666149762121820728763082018362948102944 rfl
  have hInt18 : (920249733875221032819687931040043649088969 : Int) * 1099511627776 < ((1282152990535 : Int)+1) * 789161114409066131732652664063500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731494964646944311003889582045137064397055 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK)) = N3.frac (1282152990535) 1099511627776 := root129_rdn_cert (1282152990535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P05LogDown = N3.frac (1282152990535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282152990535 : Int) * 1099511627776 = (1282152990535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK)) = q11EdgeS002G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P05LogUp_exact : rup (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK) = q11EdgeS002G012082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogArgument = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := rfl
  have hInt10 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (789161114409066131732652664063500012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920249733875221032819687931040043649088969 : Int) * 1 * (789161114409066131732652664063500012500000 : Int) = (920249733875221032819687931040043649088969 : Int) * 394580557204533065866326332031750006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK) = N3.frac (920249733875221032819687931040043649088969) (789161114409066131732652664063500012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (789161114409066131732652664063500012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282152990536 : Int)-1) * 789161114409066131732652664063500012500000 < (920249733875221032819687931040043649088969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57666149762121820728763082018362948102943 rfl
  have hInt18 : (920249733875221032819687931040043649088969 : Int) * 1099511627776 ≤ (1282152990536 : Int) * 789161114409066131732652664063500012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731494964646944311003889582045137064397056 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK)) = N3.frac (1282152990536) 1099511627776 := root129_rup_cert (1282152990536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P05LogUp = N3.frac (160269123817) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282152990536 : Int) * 137438953472 = (160269123817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P05LogArgument / pow2z q11EdgeS002G012082P05LogK)) = q11EdgeS002G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P05LogY_exact : logCoordinate q11EdgeS002G012082P05LogDown = q11EdgeS002G012082P05LogY := by
  have hBridge1 : q11EdgeS002G012082P05LogDown = N3.frac (1282152990535) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1282152990535 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (182641362759 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P05LogDown - (1 : Rat)) = N3.frac (182641362759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1282152990535 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2381664618311 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P05LogDown + (1 : Rat)) = N3.frac (2381664618311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182641362759 : Int) * 1099511627776 * (2381664618311 : Int) = (182641362759 : Int) * 1099511627776 * (2381664618311 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P05LogDown - (1 : Rat)) / (q11EdgeS002G012082P05LogDown + (1 : Rat))) = N3.frac (182641362759) (2381664618311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P05LogDown = ((q11EdgeS002G012082P05LogDown - (1 : Rat)) / (q11EdgeS002G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P05LogDown = N3.frac (182641362759) (2381664618311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt23 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182641362759 : Int) * 2381664618311 = (182641362759 : Int) * 2381664618311 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P05LogDown = q11EdgeS002G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P05LogH0 : Rat := ((2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852 : Rat) / 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385)
def q11EdgeS002G012082P05LogH1 : Rat := ((399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721 : Rat) / 1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555)
def q11EdgeS002G012082P05LogH2 : Rat := ((14112474515052056854744473753755007956684483437175265385510642040113410976352 : Rat) / 70265858835010820389052699473051504118099306210473935713065412797478646723985)
def q11EdgeS002G012082P05LogH3 : Rat := ((355554792251764306201752343211997670179286740047831 : Rat) / 2477497042603789675174679691160856840599822340755757)
def q11EdgeS002G012082P05LogH4 : Rat := ((62695810701773476170248660 : Rat) / 561560309057333650332779379)
def q11EdgeS002G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P05LogP1 : Rat := ((33357867390464632092081 : Rat) / 5672326354114481316492721)
def q11EdgeS002G012082P05LogP2 : Rat := ((1112747316839823683525768417258171566862910561 : Rat) / 32175286267581684093177658326764374553244445983841)
def q11EdgeS002G012082P05LogP3 : Rat := ((37118877434238170419814717150400023955265269204272849698082219367441 : Rat) / 182508724246781351659877141488445465241816379767464768085884189084360121361)
def q11EdgeS002G012082P05LogP4 : Rat := ((1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721 : Rat) / 1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281)
def q11EdgeS002G012082P05LogP5 : Rat := ((41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401 : Rat) / 5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601)
def q11EdgeS002G012082P05LogP6 : Rat := ((1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481 : Rat) / 33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321)
theorem q11EdgeS002G012082P05LogH6_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 6 0 = q11EdgeS002G012082P05LogH6 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P05LogH5_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 5 1 = q11EdgeS002G012082P05LogH5 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5672326354114481316492721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH6)) = q11EdgeS002G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 5 0 q11EdgeS002G012082P05LogH6 q11EdgeS002G012082P05LogH5 q11EdgeS002G012082P05LogH6_exact hBridge32
theorem q11EdgeS002G012082P05LogH4_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 4 2 = q11EdgeS002G012082P05LogH4 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH4 = N3.frac (62695810701773476170248660) (561560309057333650332779379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62395589895259294481419931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (1 : Int) * (62395589895259294481419931 : Int) = (33357867390464632092081 : Int) * 5672326354114481316492721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH5) = N3.frac (33357867390464632092081) (62395589895259294481419931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62395589895259294481419931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561560309057333650332779379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62395589895259294481419931 + (33357867390464632092081 : Int) * 9) * (561560309057333650332779379 : Int) = (62695810701773476170248660 : Int) * 9 * 62395589895259294481419931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH5)) = N3.frac (62695810701773476170248660) (561560309057333650332779379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561560309057333650332779379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561560309057333650332779379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62695810701773476170248660 : Int) * 561560309057333650332779379 = (62695810701773476170248660 : Int) * 561560309057333650332779379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH5)) = q11EdgeS002G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 4 1 q11EdgeS002G012082P05LogH5 q11EdgeS002G012082P05LogH4 q11EdgeS002G012082P05LogH5_exact hBridge32
theorem q11EdgeS002G012082P05LogH3_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 3 3 = q11EdgeS002G012082P05LogH3 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH3 = N3.frac (355554792251764306201752343211997670179286740047831) (2477497042603789675174679691160856840599822340755757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH4 = N3.frac (62695810701773476170248660) (561560309057333650332779379) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561560309057333650332779379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (353928148943398525024954241594408120085688905822251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (62695810701773476170248660 : Int) * (353928148943398525024954241594408120085688905822251 : Int) = (232377615480825882399728802512792870513976317940 : Int) * 5672326354114481316492721 * 561560309057333650332779379 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH4) = N3.frac (232377615480825882399728802512792870513976317940) (353928148943398525024954241594408120085688905822251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353928148943398525024954241594408120085688905822251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2477497042603789675174679691160856840599822340755757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 353928148943398525024954241594408120085688905822251 + (232377615480825882399728802512792870513976317940 : Int) * 7) * (2477497042603789675174679691160856840599822340755757 : Int) = (355554792251764306201752343211997670179286740047831 : Int) * 7 * 353928148943398525024954241594408120085688905822251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH4)) = N3.frac (355554792251764306201752343211997670179286740047831) (2477497042603789675174679691160856840599822340755757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2477497042603789675174679691160856840599822340755757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2477497042603789675174679691160856840599822340755757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355554792251764306201752343211997670179286740047831 : Int) * 2477497042603789675174679691160856840599822340755757 = (355554792251764306201752343211997670179286740047831 : Int) * 2477497042603789675174679691160856840599822340755757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH4)) = q11EdgeS002G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 3 2 q11EdgeS002G012082P05LogH4 q11EdgeS002G012082P05LogH3 q11EdgeS002G012082P05LogH4_exact hBridge32
theorem q11EdgeS002G012082P05LogH2_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 2 4 = q11EdgeS002G012082P05LogH2 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH2 = N3.frac (14112474515052056854744473753755007956684483437175265385510642040113410976352) (70265858835010820389052699473051504118099306210473935713065412797478646723985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH3 = N3.frac (355554792251764306201752343211997670179286740047831) (2477497042603789675174679691160856840599822340755757) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2477497042603789675174679691160856840599822340755757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14053171767002164077810539894610300823619861242094787142613082559495729344797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (355554792251764306201752343211997670179286740047831 : Int) * (14053171767002164077810539894610300823619861242094787142613082559495729344797 : Int) = (11860549609978555386786771828941426612924439016095648579511896123536326311 : Int) * 5672326354114481316492721 * 2477497042603789675174679691160856840599822340755757 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH3) = N3.frac (11860549609978555386786771828941426612924439016095648579511896123536326311) (14053171767002164077810539894610300823619861242094787142613082559495729344797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14053171767002164077810539894610300823619861242094787142613082559495729344797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70265858835010820389052699473051504118099306210473935713065412797478646723985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14053171767002164077810539894610300823619861242094787142613082559495729344797 + (11860549609978555386786771828941426612924439016095648579511896123536326311 : Int) * 5) * (70265858835010820389052699473051504118099306210473935713065412797478646723985 : Int) = (14112474515052056854744473753755007956684483437175265385510642040113410976352 : Int) * 5 * 14053171767002164077810539894610300823619861242094787142613082559495729344797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH3)) = N3.frac (14112474515052056854744473753755007956684483437175265385510642040113410976352) (70265858835010820389052699473051504118099306210473935713065412797478646723985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70265858835010820389052699473051504118099306210473935713065412797478646723985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70265858835010820389052699473051504118099306210473935713065412797478646723985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14112474515052056854744473753755007956684483437175265385510642040113410976352 : Int) * 70265858835010820389052699473051504118099306210473935713065412797478646723985 = (14112474515052056854744473753755007956684483437175265385510642040113410976352 : Int) * 70265858835010820389052699473051504118099306210473935713065412797478646723985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH3)) = q11EdgeS002G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 2 3 q11EdgeS002G012082P05LogH3 q11EdgeS002G012082P05LogH2 q11EdgeS002G012082P05LogH3_exact hBridge32
theorem q11EdgeS002G012082P05LogH1_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 1 5 = q11EdgeS002G012082P05LogH1 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH1 = N3.frac (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721) (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH2 = N3.frac (14112474515052056854744473753755007956684483437175265385510642040113410976352) (70265858835010820389052699473051504118099306210473935713065412797478646723985) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70265858835010820389052699473051504118099306210473935713065412797478646723985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (14112474515052056854744473753755007956684483437175265385510642040113410976352 : Int) * (398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185 : Int) = (470762053424418180065675080914137151538356447144389011485766761892998416505307846025727378577468512 : Int) * 5672326354114481316492721 * 70265858835010820389052699473051504118099306210473935713065412797478646723985 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH2) = N3.frac (470762053424418180065675080914137151538356447144389011485766761892998416505307846025727378577468512) (398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185 + (470762053424418180065675080914137151538356447144389011485766761892998416505307846025727378577468512 : Int) * 3) * (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 : Int) = (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721 : Int) * 3 * 398570882864319742391907890139255711070376100871068014529558760536489047494331779618537367856748613185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH2)) = N3.frac (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721) (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721 : Int) * 1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 = (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721 : Int) * 1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH2)) = q11EdgeS002G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 1 4 q11EdgeS002G012082P05LogH2 q11EdgeS002G012082P05LogH1 q11EdgeS002G012082P05LogH2_exact hBridge32
theorem q11EdgeS002G012082P05LogH0_exact : hsum (q11EdgeS002G012082P05LogY ^ 2) 0 6 = q11EdgeS002G012082P05LogH0 := by
  have hBridge1 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt2 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge6 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge8 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P05LogH0 = N3.frac (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852) (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P05LogH1 = N3.frac (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721) (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555) := rfl
  have hInt19 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33357867390464632092081 : Int) * (399983169024592996932104915381998122524991170212501181564016060822168042743847703156614549992481018721 : Int) * (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) = (4447528503580057952334972493727990028655516227274777784150882448688609717371070632952215849967670601847852075579340118949467 : Int) * 5672326354114481316492721 * 1195712648592959227175723670417767133211128302613204043588676281609467142482995338855612103570245839555 := rfl
  have hBridge23 : ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH1) = N3.frac (4447528503580057952334972493727990028655516227274777784150882448688609717371070632952215849967670601847852075579340118949467) (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 + (4447528503580057952334972493727990028655516227274777784150882448688609717371070632952215849967670601847852075579340118949467 : Int) * 1) * (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) = (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852 : Int) * 1 * 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH1)) = N3.frac (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852) (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852 : Int) * 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 = (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852 : Int) * 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P05LogY ^ 2) * q11EdgeS002G012082P05LogH1)) = q11EdgeS002G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 0 5 q11EdgeS002G012082P05LogH1 q11EdgeS002G012082P05LogH0 q11EdgeS002G012082P05LogH1_exact hBridge32
theorem q11EdgeS002G012082P05LogP0_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P05LogP0 := by
  have hBridge1 : q11EdgeS002G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P05LogP1_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P05LogP1 := by
  have hBridge1 : q11EdgeS002G012082P05LogP1 = N3.frac (33357867390464632092081) (5672326354114481316492721) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33357867390464632092081 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 1 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP0 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33357867390464632092081 : Int) * 5672326354114481316492721 = (33357867390464632092081 : Int) * 5672326354114481316492721 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP0 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 0 q11EdgeS002G012082P05LogP0 q11EdgeS002G012082P05LogP1 q11EdgeS002G012082P05LogP0_exact hBridge19
theorem q11EdgeS002G012082P05LogP2_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P05LogP2 := by
  have hBridge1 : q11EdgeS002G012082P05LogP2 = N3.frac (1112747316839823683525768417258171566862910561) (32175286267581684093177658326764374553244445983841) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP1 = N3.frac (33357867390464632092081) (5672326354114481316492721) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32175286267581684093177658326764374553244445983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33357867390464632092081 : Int) * (33357867390464632092081 : Int) * (32175286267581684093177658326764374553244445983841 : Int) = (1112747316839823683525768417258171566862910561 : Int) * 5672326354114481316492721 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP1 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (1112747316839823683525768417258171566862910561) (32175286267581684093177658326764374553244445983841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32175286267581684093177658326764374553244445983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32175286267581684093177658326764374553244445983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1112747316839823683525768417258171566862910561 : Int) * 32175286267581684093177658326764374553244445983841 = (1112747316839823683525768417258171566862910561 : Int) * 32175286267581684093177658326764374553244445983841 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP1 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 1 q11EdgeS002G012082P05LogP1 q11EdgeS002G012082P05LogP2 q11EdgeS002G012082P05LogP1_exact hBridge19
theorem q11EdgeS002G012082P05LogP3_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P05LogP3 := by
  have hBridge1 : q11EdgeS002G012082P05LogP3 = N3.frac (37118877434238170419814717150400023955265269204272849698082219367441) (182508724246781351659877141488445465241816379767464768085884189084360121361) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP2 = N3.frac (1112747316839823683525768417258171566862910561) (32175286267581684093177658326764374553244445983841) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (32175286267581684093177658326764374553244445983841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182508724246781351659877141488445465241816379767464768085884189084360121361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1112747316839823683525768417258171566862910561 : Int) * (33357867390464632092081 : Int) * (182508724246781351659877141488445465241816379767464768085884189084360121361 : Int) = (37118877434238170419814717150400023955265269204272849698082219367441 : Int) * 32175286267581684093177658326764374553244445983841 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP2 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (37118877434238170419814717150400023955265269204272849698082219367441) (182508724246781351659877141488445465241816379767464768085884189084360121361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182508724246781351659877141488445465241816379767464768085884189084360121361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182508724246781351659877141488445465241816379767464768085884189084360121361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37118877434238170419814717150400023955265269204272849698082219367441 : Int) * 182508724246781351659877141488445465241816379767464768085884189084360121361 = (37118877434238170419814717150400023955265269204272849698082219367441 : Int) * 182508724246781351659877141488445465241816379767464768085884189084360121361 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP2 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 2 q11EdgeS002G012082P05LogP2 q11EdgeS002G012082P05LogP3 q11EdgeS002G012082P05LogP2_exact hBridge19
theorem q11EdgeS002G012082P05LogP4_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P05LogP4 := by
  have hBridge1 : q11EdgeS002G012082P05LogP4 = N3.frac (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721) (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP3 = N3.frac (37118877434238170419814717150400023955265269204272849698082219367441) (182508724246781351659877141488445465241816379767464768085884189084360121361) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (182508724246781351659877141488445465241816379767464768085884189084360121361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37118877434238170419814717150400023955265269204272849698082219367441 : Int) * (33357867390464632092081 : Int) * (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 : Int) = (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721 : Int) * 182508724246781351659877141488445465241816379767464768085884189084360121361 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP3 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721) (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721 : Int) * 1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 = (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721 : Int) * 1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP3 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 3 q11EdgeS002G012082P05LogP3 q11EdgeS002G012082P05LogP4 q11EdgeS002G012082P05LogP3_exact hBridge19
theorem q11EdgeS002G012082P05LogP5_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P05LogP5 := by
  have hBridge1 : q11EdgeS002G012082P05LogP5 = N3.frac (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401) (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP4 = N3.frac (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721) (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1238206591134226956218368265693987006638545776245151959991729167275554172447231688285334721 : Int) * (33357867390464632092081 : Int) * (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 : Int) = (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401 : Int) * 1035249046400830499719241273088975872910067794470306531245607170224646876608653973035161994433113281 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP4 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401) (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401 : Int) * 5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 = (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401 : Int) * 5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP4 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 4 q11EdgeS002G012082P05LogP4 q11EdgeS002G012082P05LogP5 q11EdgeS002G012082P05LogP4_exact hBridge19
theorem q11EdgeS002G012082P05LogP6_exact : (q11EdgeS002G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P05LogP6 := by
  have hBridge1 : q11EdgeS002G012082P05LogP6 = N3.frac (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481) (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321) := rfl
  have hBridge2 : q11EdgeS002G012082P05LogP5 = N3.frac (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401) (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601) := rfl
  have hBridge3 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hInt4 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge8 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge10 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge9.trans hBridge8
  have hInt11 : (5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41303931269054803014562843746556710127401156510666889571194958126677778407703935168580818011785580921089578444401 : Int) * (33357867390464632092081 : Int) * (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 : Int) = (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481 : Int) * 5872270448971316364774242958719568806894837844841241799479081726776224710979274476303861307193336207727453009445035804927601 * 5672326354114481316492721 := rfl
  have hBridge15 : (q11EdgeS002G012082P05LogP5 * (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481) (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481 : Int) * 33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 = (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481 : Int) * 33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 := rfl
  have hBridge19 : (q11EdgeS002G012082P05LogP5 * (q11EdgeS002G012082P05LogY ^ 2)) = q11EdgeS002G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05LogY ^ 2) 5 q11EdgeS002G012082P05LogP5 q11EdgeS002G012082P05LogP6 q11EdgeS002G012082P05LogP5_exact hBridge19
def q11EdgeS002G012082P05LogPositive : QI := ⟨((465545187459 : Rat) / 549755813888), ((116386296865 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P05LogPositive_exact : logPos q11EdgeS002G012082P05LogArgument q11EdgeS002G012082P05LogK = q11EdgeS002G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P05LogArgument q11EdgeS002G012082P05LogK q11EdgeS002G012082P05LogDown q11EdgeS002G012082P05LogUp q11EdgeS002G012082P05LogY q11EdgeS002G012082P05LogH0 q11EdgeS002G012082P05LogP6 q11EdgeS002G012082P05LogPositive
    q11EdgeS002G012082P05LogDown_exact q11EdgeS002G012082P05LogUp_exact q11EdgeS002G012082P05LogY_exact q11EdgeS002G012082P05LogH0_exact q11EdgeS002G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05LogDown = N3.frac (1282152990535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P05LogUp = N3.frac (160269123817) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G012082P05LogY = N3.frac (182641362759) (2381664618311) := rfl
  have hBridge7 : q11EdgeS002G012082P05LogH0 = N3.frac (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852) (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385) := rfl
  have hBridge8 : q11EdgeS002G012082P05LogP6 = N3.frac (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481) (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1282152990535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282152990534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2381664618311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381664618310 rfl
  have hInt15 : (0 : Int) * 2381664618311 ≤ (182641362759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182641362759 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182641362759 : Int) * (2265271651357536858390418511600761980683168086491152870583597347257535123444391744009938819119402110576917260711918125016075852 : Int) * (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) = (413732301423270864161997640227103618694769853130202538880382983135653566277190998081823901164182805813068976185614016865768222391791995668 : Int) * 2381664618311 * 2260824122853956800438083539107033990654512570263878092799446464808846513727020673376986603269434439975069408636338784897126385 := rfl
  have hBridge21 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0) = N3.frac (413732301423270864161997640227103618694769853130202538880382983135653566277190998081823901164182805813068976185614016865768222391791995668) (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (413732301423270864161997640227103618694769853130202538880382983135653566277190998081823901164182805813068976185614016865768222391791995668 : Int) * (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) = (827464602846541728323995280454207237389539706260405077760765966271307132554381996163647802328365611626137952371228033731536444783583991336 : Int) * 1 * 5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) = N3.frac (827464602846541728323995280454207237389539706260405077760765966271307132554381996163647802328365611626137952371228033731536444783583991336) (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79331901428801552895672911978150234990386864922758915417335104094923103389951986589483235908432716188755599465601134885990048139229878854749808455259234079489831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182641362759 : Int) * (1377811061977995661599070346939027185144129136582064302172785447920281467773510712534421030099900962372362473437086815790018398170888481 : Int) * (79331901428801552895672911978150234990386864922758915417335104094923103389951986589483235908432716188755599465601134885990048139229878854749808455259234079489831 : Int) = (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 2381664618311 * 33309434426187675257779953706723231586251805290678674377457639320539201779947799029661476211344546701842738397404383510221540717178752534042648492321 := rfl
  have hBridge31 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) = N3.frac (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079) (79331901428801552895672911978150234990386864922758915417335104094923103389951986589483235908432716188755599465601134885990048139229878854749808455259234079489831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2381664618311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182641362759 : Int) * (182641362759 : Int) * (5672326354114481316492721 : Int) = (33357867390464632092081 : Int) * 2381664618311 * 2381664618311 := rfl
  have hBridge36 : (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) = N3.frac (33357867390464632092081) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G012082P05LogY ^ 2) = (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogY) := pow_two q11EdgeS002G012082P05LogY
  have hBridge38 : (q11EdgeS002G012082P05LogY ^ 2) = N3.frac (33357867390464632092081) (5672326354114481316492721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5672326354114481316492721 - (33357867390464632092081 : Int) * 1) * (5672326354114481316492721 : Int) = (5638968486724016684400640 : Int) * 1 * 5672326354114481316492721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2)) = N3.frac (5638968486724016684400640) (5672326354114481316492721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79331901428801552895672911978150234990386864922758915417335104094923103389951986589483235908432716188755599465601134885990048139229878854749808455259234079489831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5672326354114481316492721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78865365675657550305683939223720710134036514176809862662215601191110321087280337712639180468797641291649112126612187961561012363396634105012632865757782385623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5638968486724016684400640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 5672326354114481316492721 * (78865365675657550305683939223720710134036514176809862662215601191110321087280337712639180468797641291649112126612187961561012363396634105012632865757782385623040 : Int) = (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 79331901428801552895672911978150234990386864922758915417335104094923103389951986589483235908432716188755599465601134885990048139229878854749808455259234079489831 * (5638968486724016684400640 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))) = N3.frac (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079) (78865365675657550305683939223720710134036514176809862662215601191110321087280337712639180468797641291649112126612187961561012363396634105012632865757782385623040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78865365675657550305683939223720710134036514176809862662215601191110321087280337712639180468797641291649112126612187961561012363396634105012632865757782385623040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * (39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 : Int) = (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 1 * 78865365675657550305683939223720710134036514176809862662215601191110321087280337712639180468797641291649112126612187961561012363396634105012632865757782385623040 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2)))) = N3.frac (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079) (39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G012082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G012082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G012082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((160269123817 : Int) * 1099511627776 - (1282152990535 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282152990535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1282152990535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1282152990535 : Int) = (1 : Int) * 1099511627776 * (1282152990535 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) / q11EdgeS002G012082P05LogDown) = N3.frac (1) (1282152990535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((827464602846541728323995280454207237389539706260405077760765966271307132554381996163647802328365611626137952371228033731536444783583991336 : Int) * 39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 - (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735) * (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) = (466604681933105911144154075926117929648436152951885020199816955161555908005291953374624631306276750571966469596229596160105628038775628135060103530091916539396421 : Int) * 5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 * 39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) = N3.frac (466604681933105911144154075926117929648436152951885020199816955161555908005291953374624631306276750571966469596229596160105628038775628135060103530091916539396421) (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G012082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((466604681933105911144154075926117929648436152951885020199816955161555908005291953374624631306276750571966469596229596160105628038775628135060103530091916539396421 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) * (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Int) = (245210548173588173325639572759246692752534888946348012486903832099279250558323849443835882714375498364883945665235979542163753756475651112924395990920623608323293079676137303093 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogK : Rat) * L2.lo)) = N3.frac (245210548173588173325639572759246692752534888946348012486903832099279250558323849443835882714375498364883945665235979542163753756475651112924395990920623608323293079676137303093) (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((827464602846541728323995280454207237389539706260405077760765966271307132554381996163647802328365611626137952371228033731536444783583991336 : Int) * 39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 + (251645289984086137705844013252450849376471545333626263586203898891084429669006738098971759632514469678623863746861474686880959431613345131655479079 : Int) * 5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735) * (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) = (466604681933144664518811625191324629626477030382688996817798333606148183405721180376793658343943992222949876824560104235122644705877407802812571985242191483174587 : Int) * 5384524821625270395111451029755686151127482821727270786437828302081039725691847714105606997887057960176061723475598299136500043131752235735 * 39432682837828775152841969611860355067018257088404931331107800595555160543640168856319590234398820645824556063306093980780506181698317052506316432878891192811520 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) = N3.frac (466604681933144664518811625191324629626477030382688996817798333606148183405721180376793658343943992222949876824560104235122644705877407802812571985242191483174587) (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282152990535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((466604681933144664518811625191324629626477030382688996817798333606148183405721180376793658343943992222949876824560104235122644705877407802812571985242191483174587 : Int) * 1282152990535 + (1 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) * (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) = (466604681935512803579381816030534683304342624739336180407801065255078658710138590871618443947107736473436011100718840158773725937117035857868286829059838333484731 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 * 1282152990535 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) / q11EdgeS002G012082P05LogDown)) = N3.frac (466604681935512803579381816030534683304342624739336180407801065255078658710138590871618443947107736473436011100718840158773725937117035857868286829059838333484731) (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G012082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((466604681935512803579381816030534683304342624739336180407801065255078658710138590871618443947107736473436011100718840158773725937117035857868286829059838333484731 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040) * (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Int) = (245210548173817712475712057412998978647183946663439039512903331981913406825236494606690226128938799346730387883304860881084021692725954091375960996695950547632536888930943308747 : Int) * 3036316578512815686768831660113247340160405795807179712495300645857747361860293001936608448048709189728490816874569236520098975990770413042986365331674621846487040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) / q11EdgeS002G012082P05LogDown)) + ((q11EdgeS002G012082P05LogK : Rat) * L2.hi)) = N3.frac (245210548173817712475712057412998978647183946663439039512903331981913406825236494606690226128938799346730387883304860881084021692725954091375960996695950547632536888930943308747) (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931090374918 : Int) * 289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 ≤ (245210548173588173325639572759246692752534888946348012486903832099279250558323849443835882714375498364883945665235979542163753756475651112924395990920623608323293079676137303093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37532275687267111176665955846218532238701306394358884878718850147585572884677024452793848109942819628370213925010287275376744873398346853137809047272412219425789027859109511168 rfl
  have hInt114 : (245210548173588173325639572759246692752534888946348012486903832099279250558323849443835882714375498364883945665235979542163753756475651112924395990920623608323293079676137303093 : Int) * 1099511627776 < ((931090374918 : Int)+1) * 289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252033438053350229556750759786529817920028799559542378596251075337810560715585903740928728798999325693331867457223259603447391478260513643667989038099999684574210972140890488831 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogK : Rat) * L2.lo))) = N3.frac (931090374918) 1099511627776 := root129_rdn_cert (931090374918 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931090374920 : Int)-1) * 289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 < (245210548173817712475712057412998978647183946663439039512903331981913406825236494606690226128938799346730387883304860881084021692725954091375960996695950547632536888930943308747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347526481166920479204850519980080863300821360776010720751036391663452292285834397272317942801383569911812790390881261183434132200777831040574940390622072828393855589308956671 rfl
  have hInt118 : (245210548173817712475712057412998978647183946663439039512903331981913406825236494606690226128938799346730387883304860881084021692725954091375960996695950547632536888930943308747 : Int) * 1099511627776 ≤ (931090374920 : Int) * 289565713740617340733416715632748350158730105953901263474969925485396133600262928193722576908942145321702081382233546878824136351658860496805798085372411904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289218187259450420254211865112768269295429284593125252754218889093732681307977093796450258966140761751790268591842665617640702219458082665765223144981789831171606144410691043328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) / q11EdgeS002G012082P05LogDown)) + ((q11EdgeS002G012082P05LogK : Rat) * L2.hi))) = N3.frac (931090374920) 1099511627776 := root129_rup_cert (931090374920 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G012082P05LogPositive.lo = N3.frac (465545187459) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G012082P05LogPositive.hi = N3.frac (116386296865) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931090374918 : Int) * 549755813888 = (465545187459 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogK : Rat) * L2.lo))) = q11EdgeS002G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931090374920 : Int) * 137438953472 = (116386296865 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P05LogY * q11EdgeS002G012082P05LogP6) / ((1 : Rat) - (q11EdgeS002G012082P05LogY ^ 2))))) + ((q11EdgeS002G012082P05LogUp - q11EdgeS002G012082P05LogDown) / q11EdgeS002G012082P05LogDown)) + ((q11EdgeS002G012082P05LogK : Rat) * L2.hi))) = q11EdgeS002G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G012082P05LogValue : QI := ⟨((465545187459 : Rat) / 549755813888), ((116386296865 : Rat) / 137438953472)⟩
theorem q11EdgeS002G012082P05LogValue_exact : logI q11EdgeS002G012082P05LogArgument = q11EdgeS002G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P05LogArgument q11EdgeS002G012082P05LogK q11EdgeS002G012082P05LogPositive q11EdgeS002G012082P05LogValue q11EdgeS002G012082P05LogK_exact q11EdgeS002G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05LogArgument = N3.frac (920249733875221032819687931040043649088969) (394580557204533065866326332031750006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394580557204533065866326332031750006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394580557204533065866326332031750006249999 rfl
  have hInt7 : (0 : Int) * 394580557204533065866326332031750006250000 < (920249733875221032819687931040043649088969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920249733875221032819687931040043649088968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P05LogPositive.lo = N3.frac (465545187459) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082P05LogPositive.hi = N3.frac (116386296865) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G012082P05LogValue.lo = N3.frac (465545187459) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082P05LogValue.hi = N3.frac (116386296865) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (465545187459 : Int) * 549755813888 = (465545187459 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082P05LogPositive.lo = q11EdgeS002G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116386296865 : Int) * 137438953472 = (116386296865 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G012082P05LogPositive.hi = q11EdgeS002G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P05AtanMagnitude : Rat := ((953888981731987678813 : Rat) / 101713049337500000000)
def q11EdgeS002G012082P05AtanReduced : Rat := ((101713049337500000000 : Rat) / 953888981731987678813)
def q11EdgeS002G012082P05AtanRatio : Rat := ((101713049337500000000 : Rat) / 953888981731987678813)
def q11EdgeS002G012082P05AtanDown : Rat := ((58620385907 : Rat) / 549755813888)
def q11EdgeS002G012082P05AtanUp : Rat := ((117240771815 : Rat) / 1099511627776)
def q11EdgeS002G012082P05AtanIndex : Nat := 0
theorem q11EdgeS002G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P05AtanArgument = q11EdgeS002G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P05AtanArgument = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt5 : (0 : Int) * 101713049337500000000 ≤ (953888981731987678813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953888981731987678813 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P05AtanMagnitude = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hInt8 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953888981731987678813 : Int) * 101713049337500000000 = (953888981731987678813 : Int) * 101713049337500000000 := rfl
  have hBridge11 : q11EdgeS002G012082P05AtanArgument = q11EdgeS002G012082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P05AtanMagnitude = q11EdgeS002G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P05AtanMagnitude = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt5 : (1 : Int) * 101713049337500000000 < (953888981731987678813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852175932394487678812 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 101713049337500000000 * (953888981731987678813 : Int) = (101713049337500000000 : Int) * 1 * (953888981731987678813 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P05AtanMagnitude) = N3.frac (101713049337500000000) (953888981731987678813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P05AtanReduced = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hInt14 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (101713049337500000000 : Int) * 953888981731987678813 = (101713049337500000000 : Int) * 953888981731987678813 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P05AtanMagnitude) = q11EdgeS002G012082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P05AtanIndex_exact : atIdx q11EdgeS002G012082P05AtanReduced = q11EdgeS002G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P05AtanReduced = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (953888981731987678813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953888981731987678812 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (101713049337500000000 : Int) * 8 < (1 : Int) * 953888981731987678813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140184587031987678812 rfl
  have hBridge13 : q11EdgeS002G012082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P05AtanIndex]
theorem q11EdgeS002G012082P05AtanRatio_exact : (q11EdgeS002G012082P05AtanReduced - (q11EdgeS002G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P05AtanReduced * ((q11EdgeS002G012082P05AtanIndex : Rat) / 4)) = q11EdgeS002G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P05AtanReduced = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((101713049337500000000 : Int) * 1 - (0 : Int) * 953888981731987678813) * (953888981731987678813 : Int) = (101713049337500000000 : Int) * 953888981731987678813 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P05AtanReduced - ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (101713049337500000000) (953888981731987678813) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101713049337500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 953888981731987678813 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P05AtanReduced * ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P05AtanReduced * ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (101713049337500000000 : Int) * 1 * (953888981731987678813 : Int) = (101713049337500000000 : Int) * 953888981731987678813 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P05AtanReduced - ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P05AtanReduced * ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (101713049337500000000) (953888981731987678813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P05AtanRatio = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hInt35 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (953888981731987678813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (101713049337500000000 : Int) * 953888981731987678813 = (101713049337500000000 : Int) * 953888981731987678813 := rfl
  have hBridge38 : ((q11EdgeS002G012082P05AtanReduced - ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P05AtanReduced * ((q11EdgeS002G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P05AtanDown_exact : rdn q11EdgeS002G012082P05AtanRatio = q11EdgeS002G012082P05AtanDown := by
  have hBridge1 : q11EdgeS002G012082P05AtanRatio = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hInt2 : 0 < (953888981731987678813 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117240771814 : Int) * 953888981731987678813 ≤ (101713049337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6441442025544623218 rfl
  have hInt4 : (101713049337500000000 : Int) * 1099511627776 < ((117240771814 : Int)+1) * 953888981731987678813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947447539706443055594 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P05AtanRatio) = N3.frac (117240771814) 1099511627776 := root129_rdn_cert (117240771814 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117240771814 : Int) * 549755813888 = (58620385907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P05AtanRatio) = q11EdgeS002G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P05AtanUp_exact : rup q11EdgeS002G012082P05AtanRatio = q11EdgeS002G012082P05AtanUp := by
  have hBridge1 : q11EdgeS002G012082P05AtanRatio = N3.frac (101713049337500000000) (953888981731987678813) := rfl
  have hInt2 : 0 < (953888981731987678813 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117240771815 : Int)-1) * 953888981731987678813 < (101713049337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6441442025544623217 rfl
  have hInt4 : (101713049337500000000 : Int) * 1099511627776 ≤ (117240771815 : Int) * 953888981731987678813 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947447539706443055595 rfl
  have hBridge5 : (rup q11EdgeS002G012082P05AtanRatio) = N3.frac (117240771815) 1099511627776 := root129_rup_cert (117240771815 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P05AtanUp = N3.frac (117240771815) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117240771815 : Int) * 1099511627776 = (117240771815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P05AtanRatio) = q11EdgeS002G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P05AtanH0 : Rat := ((8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G012082P05AtanH1 : Rat := ((9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G012082P05AtanH2 : Rat := ((18977626857467419060832977319168590292302675128562211202253833410817919837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G012082P05AtanH3 : Rat := ((8963815199077039636831689345528789438898259044015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G012082P05AtanH4 : Rat := ((3293618857145259792528143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P05AtanP1 : Rat := ((3436349643885604212649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G012082P05AtanP2 : Rat := ((11808498875032718889735669290075655211597201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G012082P05AtanP3 : Rat := ((40578130904042241518852476785775648078731630539458575685337195449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G012082P05AtanP4 : Rat := ((139440645681648987570270870244206381347293467556599209196066126962356397256685471034401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G012082P05AtanP5 : Rat := ((479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G012082P05AtanP6 : Rat := ((1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G012082P05AtanH6_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 6 0 = q11EdgeS002G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P05AtanH5_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 5 1 = q11EdgeS002G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3436349643885604212649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH6)) = q11EdgeS002G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 5 0 q11EdgeS002G012082P05AtanH6 q11EdgeS002G012082P05AtanH5 q11EdgeS002G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4203f22741fd1199 : q11EdgeS002G012082P05AtanH4 = N3.frac (3293618857145259792528143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanH4_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 4 2 = q11EdgeS002G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH4 = N3.frac (3293618857145259792528143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4203f22741fd1199
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3436349643885604212649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3436349643885604212649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH5) = N3.frac (-3436349643885604212649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3436349643885604212649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3293618857145259792528143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH5)) = N3.frac (3293618857145259792528143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3293618857145259792528143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3293618857145259792528143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH5)) = q11EdgeS002G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 4 1 q11EdgeS002G012082P05AtanH5 q11EdgeS002G012082P05AtanH4 q11EdgeS002G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4837f7368e639b0b : q11EdgeS002G012082P05AtanH3 = N3.frac (8963815199077039636831689345528789438898259044015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanH3_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 3 3 = q11EdgeS002G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH3 = N3.frac (8963815199077039636831689345528789438898259044015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4837f7368e639b0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH4 = N3.frac (3293618857145259792528143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4203f22741fd1199
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3436349643885604212649 : Int) * (3293618857145259792528143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11318025986846024221944365271887392174689080807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH4) = N3.frac (-11318025986846024221944365271887392174689080807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11318025986846024221944365271887392174689080807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8963815199077039636831689345528789438898259044015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH4)) = N3.frac (8963815199077039636831689345528789438898259044015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8963815199077039636831689345528789438898259044015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8963815199077039636831689345528789438898259044015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH4)) = q11EdgeS002G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 3 2 q11EdgeS002G012082P05AtanH4 q11EdgeS002G012082P05AtanH3 q11EdgeS002G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_79262c46f50d7a47 : q11EdgeS002G012082P05AtanH2 = N3.frac (18977626857467419060832977319168590292302675128562211202253833410817919837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanH2_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 2 4 = q11EdgeS002G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH2 = N3.frac (18977626857467419060832977319168590292302675128562211202253833410817919837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_79262c46f50d7a47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH3 = N3.frac (8963815199077039636831689345528789438898259044015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4837f7368e639b0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3436349643885604212649 : Int) * (8963815199077039636831689345528789438898259044015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-30802803167204751587233186212664852378359788458820065731336747510745735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH3) = N3.frac (-30802803167204751587233186212664852378359788458820065731336747510745735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-30802803167204751587233186212664852378359788458820065731336747510745735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18977626857467419060832977319168590292302675128562211202253833410817919837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH3)) = N3.frac (18977626857467419060832977319168590292302675128562211202253833410817919837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18977626857467419060832977319168590292302675128562211202253833410817919837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18977626857467419060832977319168590292302675128562211202253833410817919837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH3)) = q11EdgeS002G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 2 3 q11EdgeS002G012082P05AtanH3 q11EdgeS002G012082P05AtanH2 q11EdgeS002G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4807c94ac87d89d4 : q11EdgeS002G012082P05AtanH1 = N3.frac (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanH1_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 1 5 = q11EdgeS002G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH1 = N3.frac (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4807c94ac87d89d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH2 = N3.frac (18977626857467419060832977319168590292302675128562211202253833410817919837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_79262c46f50d7a47
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3436349643885604212649 : Int) * (18977626857467419060832977319168590292302675128562211202253833410817919837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-65213761293452043664878746696891206220604337507085708940582333139832085001906982247346383418213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH2) = N3.frac (-65213761293452043664878746696891206220604337507085708940582333139832085001906982247346383418213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-65213761293452043664878746696891206220604337507085708940582333139832085001906982247346383418213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH2)) = N3.frac (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH2)) = q11EdgeS002G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 1 4 q11EdgeS002G012082P05AtanH2 q11EdgeS002G012082P05AtanH1 q11EdgeS002G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee9cda570e47735d : q11EdgeS002G012082P05AtanH0 = N3.frac (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanH0_exact : hsum (-q11EdgeS002G012082P05AtanDown ^ 2) 0 6 = q11EdgeS002G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge8 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (-3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P05AtanH0 = N3.frac (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee9cda570e47735d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P05AtanH1 = N3.frac (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4807c94ac87d89d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3436349643885604212649 : Int) * (9571758998427841492140785591685267748334566456719218780468921795901823318422467374301564594752667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-32891910625606340764247245267215127340733656433383449215436864269685702889383710399675366505289994407972631415427884883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH1) = N3.frac (-32891910625606340764247245267215127340733656433383449215436864269685702889383710399675366505289994407972631415427884883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-32891910625606340764247245267215127340733656433383449215436864269685702889383710399675366505289994407972631415427884883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH1)) = N3.frac (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P05AtanDown ^ 2)) * q11EdgeS002G012082P05AtanH1)) = q11EdgeS002G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P05AtanDown ^ 2) 0 5 q11EdgeS002G012082P05AtanH1 q11EdgeS002G012082P05AtanH0 q11EdgeS002G012082P05AtanH1_exact hBridge33
theorem q11EdgeS002G012082P05AtanP0_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff8f6a02271948ab : q11EdgeS002G012082P05AtanP1 = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP1_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP1 = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ff8f6a02271948ab
  have hBridge2 : q11EdgeS002G012082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP0 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3436349643885604212649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3436349643885604212649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP0 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 0 q11EdgeS002G012082P05AtanP0 q11EdgeS002G012082P05AtanP1 q11EdgeS002G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5928b9bcf6e6f55e : q11EdgeS002G012082P05AtanP2 = N3.frac (11808498875032718889735669290075655211597201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP2_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP2 = N3.frac (11808498875032718889735669290075655211597201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5928b9bcf6e6f55e
  have hBridge2 : q11EdgeS002G012082P05AtanP1 = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ff8f6a02271948ab
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3436349643885604212649 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11808498875032718889735669290075655211597201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP1 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (11808498875032718889735669290075655211597201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11808498875032718889735669290075655211597201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11808498875032718889735669290075655211597201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP1 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 1 q11EdgeS002G012082P05AtanP1 q11EdgeS002G012082P05AtanP2 q11EdgeS002G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c7bdd35a3c20a77 : q11EdgeS002G012082P05AtanP3 = N3.frac (40578130904042241518852476785775648078731630539458575685337195449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP3_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP3 = N3.frac (40578130904042241518852476785775648078731630539458575685337195449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7bdd35a3c20a77
  have hBridge2 : q11EdgeS002G012082P05AtanP2 = N3.frac (11808498875032718889735669290075655211597201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5928b9bcf6e6f55e
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11808498875032718889735669290075655211597201 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (40578130904042241518852476785775648078731630539458575685337195449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP2 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (40578130904042241518852476785775648078731630539458575685337195449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40578130904042241518852476785775648078731630539458575685337195449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (40578130904042241518852476785775648078731630539458575685337195449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP2 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 2 q11EdgeS002G012082P05AtanP2 q11EdgeS002G012082P05AtanP3 q11EdgeS002G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5dce0dea61a41a4d : q11EdgeS002G012082P05AtanP4 = N3.frac (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP4_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP4 = N3.frac (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5dce0dea61a41a4d
  have hBridge2 : q11EdgeS002G012082P05AtanP3 = N3.frac (40578130904042241518852476785775648078731630539458575685337195449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c7bdd35a3c20a77
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40578130904042241518852476785775648078731630539458575685337195449 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP3 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP3 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 3 q11EdgeS002G012082P05AtanP3 q11EdgeS002G012082P05AtanP4 q11EdgeS002G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e287389ab9e1bdd : q11EdgeS002G012082P05AtanP5 = N3.frac (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP5_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP5 = N3.frac (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e287389ab9e1bdd
  have hBridge2 : q11EdgeS002G012082P05AtanP4 = N3.frac (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5dce0dea61a41a4d
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139440645681648987570270870244206381347293467556599209196066126962356397256685471034401 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP4 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP4 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 4 q11EdgeS002G012082P05AtanP4 q11EdgeS002G012082P05AtanP5 q11EdgeS002G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af5fc79fa5b6fac0 : q11EdgeS002G012082P05AtanP6 = N3.frac (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanP6_exact : (q11EdgeS002G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P05AtanP6 = N3.frac (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af5fc79fa5b6fac0
  have hBridge2 : q11EdgeS002G012082P05AtanP5 = N3.frac (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9e287389ab9e1bdd
  have hBridge3 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58620385907 : Int) * (58620385907 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3436349643885604212649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P05AtanDown ^ 2) = (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanDown) := pow_two q11EdgeS002G012082P05AtanDown
  have hBridge10 : (q11EdgeS002G012082P05AtanDown ^ 2) = N3.frac (3436349643885604212649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (479166813131313213318576675922135642963374200961283045977587220895624262788413805006585917195701393198338249 : Int) * (3436349643885604212649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P05AtanP5 * (q11EdgeS002G012082P05AtanDown ^ 2)) = N3.frac (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P05AtanP5 * (q11EdgeS002G012082P05AtanDown ^ 2)) = q11EdgeS002G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P05AtanDown ^ 2) 5 q11EdgeS002G012082P05AtanP5 q11EdgeS002G012082P05AtanP6 q11EdgeS002G012082P05AtanP5_exact hBridge19
def q11EdgeS002G012082P05AtanSeries : QI := ⟨((2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Rat) / (45045 * 2 ^ 507)), ((2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082P05AtanShifted : QI := ⟨((2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Rat) / (45045 * 2 ^ 507)), ((2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082P05AtanPositive : QI := ⟨((527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G012082P05AtanValue : QI := ⟨((402577346795 : Rat) / 274877906944), ((805154693591 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5d30f243bfe7703a : q11EdgeS002G012082P05AtanSeries.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1b5fac4b19b1621 : q11EdgeS002G012082P05AtanSeries.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanSeries_exact : atser q11EdgeS002G012082P05AtanRatio = q11EdgeS002G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P05AtanRatio q11EdgeS002G012082P05AtanDown q11EdgeS002G012082P05AtanUp q11EdgeS002G012082P05AtanH0 q11EdgeS002G012082P05AtanP6 q11EdgeS002G012082P05AtanSeries
    q11EdgeS002G012082P05AtanDown_exact q11EdgeS002G012082P05AtanUp_exact q11EdgeS002G012082P05AtanH0_exact q11EdgeS002G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05AtanDown = N3.frac (58620385907) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P05AtanUp = N3.frac (117240771815) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P05AtanH0 = N3.frac (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ee9cda570e47735d
  have hBridge7 : q11EdgeS002G012082P05AtanP6 = N3.frac (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_af5fc79fa5b6fac0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58620385907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58620385907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58620385907 : Int) * (8704896983486833369350752687340632670073749324185034003868776681055845557157837714787552318177988898097305191715011631277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (510284420452678378564746188572825200681254995534107141580705020031496322778783872950525317411546160319625728375088600990451331213239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) = N3.frac (510284420452678378564746188572825200681254995534107141580705020031496322778783872950525317411546160319625728375088600990451331213239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58620385907 : Int) * (1646584707665588020979160958101565789980124969665873638253711003391854172957097329226727406266735779109382912515121815900826311601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) = N3.frac (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat)) = N3.frac (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((510284420452678378564746188572825200681254995534107141580705020031496322778783872950525317411546160319625728375088600990451331213239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) - ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat))) = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((510284420452678378564746188572825200681254995534107141580705020031496322778783872950525317411546160319625728375088600990451331213239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (96523430991921550893874827368981644709584239581900181522730656593682677559013368793829790454049221548596335096268060821221047226230051007107 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2004912036505407771902624301061448055334848058335431183080620928877203712850944429135336327596714523123460949430726112161585259757108068833733144169374983963 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) + ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat))) = N3.frac (2004912036505407771902624301061448055334848058335431183080620928877203712850944429135336327596714523123460949430726112161585259757108068833733144169374983963) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((117240771815 : Int) * 549755813888 - (58620385907 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G012082P05AtanUp - q11EdgeS002G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2004912036505407771902624301061448055334848058335431183080620928877203712850944429135336327596714523123460949430726112161585259757108068833733144169374983963 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) + ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P05AtanUp - q11EdgeS002G012082P05AtanDown)) = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P05AtanSeries.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d30f243bfe7703a
  have hBridge52 : q11EdgeS002G012082P05AtanSeries.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1b5fac4b19b1621
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) - ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat))) = q11EdgeS002G012082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanH0) + ((q11EdgeS002G012082P05AtanDown * q11EdgeS002G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P05AtanUp - q11EdgeS002G012082P05AtanDown)) = q11EdgeS002G012082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a9eaceec8add651 : q11EdgeS002G012082P05AtanShifted.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a93f41146cd7d065 : q11EdgeS002G012082P05AtanShifted.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanShifted_exact : atanS q11EdgeS002G012082P05AtanReduced = q11EdgeS002G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P05AtanReduced q11EdgeS002G012082P05AtanRatio q11EdgeS002G012082P05AtanIndex q11EdgeS002G012082P05AtanSeries q11EdgeS002G012082P05AtanShifted
    q11EdgeS002G012082P05AtanIndex_exact q11EdgeS002G012082P05AtanRatio_exact q11EdgeS002G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05AtanSeries.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d30f243bfe7703a
  have hBridge5 : q11EdgeS002G012082P05AtanSeries.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a1b5fac4b19b1621
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P05AtanSeries.lo) = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P05AtanSeries.hi) = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P05AtanShifted.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a9eaceec8add651
  have hBridge17 : q11EdgeS002G012082P05AtanShifted.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a93f41146cd7d065
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P05AtanSeries.lo) = q11EdgeS002G012082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P05AtanSeries.hi) = q11EdgeS002G012082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_95459102ef65ff5f : q11EdgeS002G012082P05AtanPositive.lo = N3.frac (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0541180298b9cf27 : q11EdgeS002G012082P05AtanPositive.hi = N3.frac (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P05AtanPositive_exact : atanP q11EdgeS002G012082P05AtanMagnitude = q11EdgeS002G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P05AtanMagnitude q11EdgeS002G012082P05AtanReduced q11EdgeS002G012082P05AtanShifted q11EdgeS002G012082P05AtanPositive
    q11EdgeS002G012082P05AtanReduced_exact q11EdgeS002G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05AtanMagnitude = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt7 : (1 : Int) * 101713049337500000000 < (953888981731987678813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852175932394487678812 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P05AtanShifted.lo = N3.frac (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a9eaceec8add651
  have hBridge24 : q11EdgeS002G012082P05AtanShifted.hi = N3.frac (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a93f41146cd7d065
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2004912036522573197128330339887447084536023983169714093644139437848205998647614945489723088138501533427720592477710292351082789216132172113087824444231165723 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P05AtanShifted.hi) = N3.frac (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2004912036504738864525850284713753502781181015537593764300318360619251189400750208179852364950973282675614388325394339559368122095617006976455369915895732453 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P05AtanShifted.lo) = N3.frac (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P05AtanPositive.lo = N3.frac (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95459102ef65ff5f
  have hBridge46 : q11EdgeS002G012082P05AtanPositive.hi = N3.frac (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0541180298b9cf27
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P05AtanShifted.hi) = q11EdgeS002G012082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P05AtanShifted.lo) = q11EdgeS002G012082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P05AtanValue_exact : atanI q11EdgeS002G012082P05AtanArgument = q11EdgeS002G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P05AtanArgument q11EdgeS002G012082P05AtanMagnitude q11EdgeS002G012082P05AtanPositive q11EdgeS002G012082P05AtanValue
    q11EdgeS002G012082P05AtanMagnitude_exact q11EdgeS002G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05AtanArgument = N3.frac (953888981731987678813) (101713049337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt7 : (0 : Int) * 101713049337500000000 ≤ (953888981731987678813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953888981731987678813 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P05AtanPositive.lo = N3.frac (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95459102ef65ff5f
  have hBridge10 : q11EdgeS002G012082P05AtanPositive.hi = N3.frac (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0541180298b9cf27
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1610309387180 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336767138236436621499762948330870630030523860678317622994438637792077484630415607713772609325395538242777555065318857940116349691111483283385897045945425742201263275114496 rfl
  have hInt13 : (527222545164239175286046400142293223196671486256850278862995566182951811956573546788202143190714917687897219558707078332786762362905977440033054422157210593808378167288721 : Int) * 1099511627776 < ((1610309387180 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23217920192962085860452212542174301150136883862722058261115218838514182505933428723524513010591651109912119462332371060396812713940781194366015857529774257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P05AtanPositive.lo) = N3.frac (1610309387180) 1099511627776 := root129_rdn_cert (1610309387180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1610309387182 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 350795144645639228659499424613852308971803933197979503075168372241805675004448513273531416156527125081474341573462403769256616854055295272173401484379967210190240871350271 rfl
  have hInt17 : (527222545164579338186910962717263656937231621349853052525243113474629689677404857966456090356725189381316199603834202710178313364643415048975906003231838548086480993524847 : Int) * 1099511627776 ≤ (1610309387182 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9189913783759478700715736259192622208856811343060178180385484388785992131900523163765706179460064271215332954188825231256545550996969205578511419095232789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G012082P05AtanPositive.hi) = N3.frac (1610309387182) 1099511627776 := root129_rup_cert (1610309387182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P05AtanValue.lo = N3.frac (402577346795) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G012082P05AtanValue.hi = N3.frac (805154693591) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610309387180 : Int) * 274877906944 = (402577346795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P05AtanPositive.lo) = q11EdgeS002G012082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610309387182 : Int) * 549755813888 = (805154693591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P05AtanPositive.hi) = q11EdgeS002G012082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P05 : EV := ⟨⟨((-175491355077 : Rat) / 274877906944), ((-701965420305 : Rat) / 1099511627776)⟩, ⟨((465545187459 : Rat) / 1099511627776), ((116386296865 : Rat) / 274877906944)⟩, ⟨((402577346795 : Rat) / 274877906944), ((805154693591 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G012082P05AtU_exact : edge q11EdgeS002G012082P05U q11EdgeS002G012082Y = q11EdgeS002G012082P05 := by
  refine q11Edge082_exact q11EdgeS002G012082P05U q11EdgeS002G012082Y q11EdgeS002G012082P05LogArgument q11EdgeS002G012082P05AtanArgument q11EdgeS002G012082P05LogValue q11EdgeS002G012082P05AtanValue q11EdgeS002G012082P05
    q11EdgeS002G012082P05LogArgument_exact q11EdgeS002G012082P05AtanArgument_exact q11EdgeS002G012082P05LogValue_exact q11EdgeS002G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P05U = N3.frac (953888981731987678813) (628156475095603122500) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (628156475095603122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628156475095603122499 rfl
  have hInt18 : (0 : Int) * 628156475095603122500 ≤ (953888981731987678813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953888981731987678813 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P05LogValue.lo = N3.frac (465545187459) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082P05LogValue.hi = N3.frac (116386296865) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (465545187459 : Int) * (1099511627776 : Int) = (465545187459 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) = N3.frac (465545187459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116386296865 : Int) * (274877906944 : Int) = (116386296865 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) = N3.frac (116386296865) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P05AtanValue.lo = N3.frac (402577346795) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G012082P05AtanValue.hi = N3.frac (805154693591) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((465545187459 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633966440317 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-633966440317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (953888981731987678813 : Int) * (-633966440317 : Int) * (690665348430400994440443330560000 : Int) = (-604733602206236070069981129903721 : Int) * 628156475095603122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (-604733602206236070069981129903721) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (83012662070961657985630208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (402577346795 : Int) * (83012662070961657985630208 : Int) = (19686235354192155047265625 : Int) * 251262590038241249 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.lo) = N3.frac (19686235354192155047265625) (83012662070961657985630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (83012662070961657985630208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-604733602206236070069981129903721 : Int) * 83012662070961657985630208 + (19686235354192155047265625 : Int) * 690665348430400994440443330560000) * (690665348430400994440443330560000 : Int) = (-440944124059357340076731129903721 : Int) * 690665348430400994440443330560000 * 83012662070961657985630208 := rfl
  have hBridge57 : ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.lo)) = N3.frac (-440944124059357340076731129903721) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116386296865 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158491610079 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-158491610079) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (953888981731987678813 : Int) * (-158491610079 : Int) * (172666337107600248610110832640000 : Int) = (-151183400551320545272062285556227 : Int) * 628156475095603122500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151183400551320545272062285556227) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (805154693591 : Int) * (2158329213845003107626385408 : Int) = (511842119209631737787265625 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.hi) = N3.frac (511842119209631737787265625) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172666337107600248610110832640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151183400551320545272062285556227 : Int) * 2158329213845003107626385408 + (511842119209631737787265625 : Int) * 172666337107600248610110832640000) * (172666337107600248610110832640000 : Int) = (-110236031014550006249081035556227 : Int) * 172666337107600248610110832640000 * 2158329213845003107626385408 := rfl
  have hBridge77 : ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.hi)) = N3.frac (-110236031014550006249081035556227) (172666337107600248610110832640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690665348430400994440443330560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-701965420308 : Int) * 690665348430400994440443330560000 ≤ (-440944124059357340076731129903721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351228315146728428873794143125504 rfl
  have hInt80 : (-440944124059357340076731129903721 : Int) * 1099511627776 < ((-701965420308 : Int)+1) * 690665348430400994440443330560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339437033283672565566649187434495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.lo))) = N3.frac (-701965420308) 1099511627776 := root129_rdn_cert (-701965420308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172666337107600248610110832640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-701965420305 : Int)-1) * 172666337107600248610110832640000 < (-110236031014550006249081035556227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60594751548481446822341244878847 rfl
  have hInt84 : (-110236031014550006249081035556227 : Int) * 1099511627776 ≤ (-701965420305 : Int) * 172666337107600248610110832640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112071585559118801787769587761152 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.hi))) = N3.frac (-701965420305) 1099511627776 := root129_rup_cert (-701965420305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P05.g.lo = N3.frac (-175491355077) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-701965420308 : Int) * 274877906944 = (-175491355077 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.lo))) = q11EdgeS002G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P05.g.hi = N3.frac (-701965420305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-701965420305 : Int) * 1099511627776 = (-701965420305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P05AtanValue.hi))) = q11EdgeS002G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P05.l.lo = N3.frac (465545187459) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (465545187459 : Int) * 1099511627776 = (465545187459 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.lo) = q11EdgeS002G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P05.l.hi = N3.frac (116386296865) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116386296865 : Int) * 274877906944 = (116386296865 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P05LogValue.hi) = q11EdgeS002G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P05.a.lo = N3.frac (402577346795) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (402577346795 : Int) * 274877906944 = (402577346795 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G012082P05AtanValue.lo = q11EdgeS002G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P05.a.hi = N3.frac (805154693591) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (805154693591 : Int) * 549755813888 = (805154693591 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G012082P05AtanValue.hi = q11EdgeS002G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P05_exact : edge (q11EdgeS002G012082X - pinnedEdge 5) q11EdgeS002G012082Y = q11EdgeS002G012082P05 := by
  rw [q11EdgeS002G012082P05U_exact]
  exact q11EdgeS002G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
