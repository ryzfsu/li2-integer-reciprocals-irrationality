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
def q11EdgeS002G012082P01U : Rat := ((1267967219279789240063 : Rat) / 628156475095603122500)
def q11EdgeS002G012082P01LogArgument : Rat := ((1618086413573653839524799258449031044243969 : Rat) / 394580557204533065866326332031750006250000)
def q11EdgeS002G012082P01AtanArgument : Rat := ((1267967219279789240063 : Rat) / 101713049337500000000)
theorem q11EdgeS002G012082P01U_exact : q11EdgeS002G012082X - pinnedEdge 1 = q11EdgeS002G012082P01U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (12 : Int) * 1256312950191206245000) * (628156475095603122500 : Int) = (1267967219279789240063 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 1) = N3.frac (1267967219279789240063) (628156475095603122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P01U = N3.frac (1267967219279789240063) (628156475095603122500) := rfl
  have hInt9 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1267967219279789240063 : Int) * 628156475095603122500 = (1267967219279789240063 : Int) * 628156475095603122500 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 1) = q11EdgeS002G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P01LogArgument_exact : q11EdgeS002G012082P01U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P01LogArgument := by
  have hBridge1 : q11EdgeS002G012082P01U = N3.frac (1267967219279789240063) (628156475095603122500) := rfl
  have hInt2 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267967219279789240063 : Int) * (1267967219279789240063 : Int) * (394580557204533065866326332031750006250000 : Int) = (1607740869168121130335893008449031044243969 : Int) * 628156475095603122500 * 628156475095603122500 := rfl
  have hBridge6 : (q11EdgeS002G012082P01U * q11EdgeS002G012082P01U) = N3.frac (1607740869168121130335893008449031044243969) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01U ^ 2) = (q11EdgeS002G012082P01U * q11EdgeS002G012082P01U) := pow_two q11EdgeS002G012082P01U
  have hBridge8 : (q11EdgeS002G012082P01U ^ 2) = N3.frac (1607740869168121130335893008449031044243969) (394580557204533065866326332031750006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1607740869168121130335893008449031044243969 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 394580557204533065866326332031750006250000) * (394580557204533065866326332031750006250000 : Int) = (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P01U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P01LogArgument = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := rfl
  have hInt23 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 = (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 := rfl
  have hBridge26 : ((q11EdgeS002G012082P01U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P01AtanArgument_exact : q11EdgeS002G012082P01U / q11EdgeS002G012082Y = q11EdgeS002G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P01U = N3.frac (1267967219279789240063) (628156475095603122500) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1267967219279789240063 : Int) * 251262590038241249 * (101713049337500000000 : Int) = (1267967219279789240063 : Int) * 628156475095603122500 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P01U / q11EdgeS002G012082Y) = N3.frac (1267967219279789240063) (101713049337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P01AtanArgument = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hInt10 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1267967219279789240063 : Int) * 101713049337500000000 = (1267967219279789240063 : Int) * 101713049337500000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P01U / q11EdgeS002G012082Y) = q11EdgeS002G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P01LogK : Int := 2
def q11EdgeS002G012082P01LogDown : Rat := ((35225396191 : Rat) / 34359738368)
def q11EdgeS002G012082P01LogUp : Rat := ((1127212678113 : Rat) / 1099511627776)
def q11EdgeS002G012082P01LogY : Rat := ((865657823 : Rat) / 69585134559)
theorem q11EdgeS002G012082P01LogK_exact : logRed q11EdgeS002G012082P01LogArgument = q11EdgeS002G012082P01LogK := by
  have hBridge1 : q11EdgeS002G012082P01LogArgument = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := rfl
  have hInt2 : (394580557204533065866326332031750006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15069960571901057144665760854238497112129 : Int) * 1618086413573653839524799258449031044243969 + (-61798530133465010176485894665116813893540 : Int) * 394580557204533065866326332031750006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P01LogArgument.num = (1618086413573653839524799258449031044243969 : Int) ∧ q11EdgeS002G012082P01LogArgument.den = (394580557204533065866326332031750006250000 : Nat) := N3.canonical hInt2 (15069960571901057144665760854238497112129) (-61798530133465010176485894665116813893540) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1618086413573653839524799258449031044243969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1618086413573653839524799258449031044243969 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1618086413573653839524799258449031044243969 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394580557204533065866326332031750006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394580557204533065866326332031750006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394580557204533065866326332031750006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1618086413573653839524799258449031044243969 : Int) * 1 * (1578322228818132263465305328127000025000000 : Int) = (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P01LogArgument / pow2z (2 : Int)) = N3.frac (1618086413573653839524799258449031044243969) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1618086413573653839524799258449031044243969 : Int) * 3 ≤ (4 : Int) * 1578322228818132263465305328127000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1459029674551567535286823537160906967268093 rfl
  have hBridge42 : (q11EdgeS002G012082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt45 : (2 : Int) * 1578322228818132263465305328127000025000000 ≤ (1618086413573653839524799258449031044243969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1697614783084696991643787119093093082731907 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G012082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1618086413573653839524799258449031044243969 : Int) - (Nat.log2 394580557204533065866326332031750006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G012082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G012082P01LogDown_exact : rdn (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK) = q11EdgeS002G012082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogArgument = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := rfl
  have hInt10 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1618086413573653839524799258449031044243969 : Int) * 1 * (1578322228818132263465305328127000025000000 : Int) = (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK) = N3.frac (1618086413573653839524799258449031044243969) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1578322228818132263465305328127000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127212678112 : Int) * 1578322228818132263465305328127000025000000 ≤ (1618086413573653839524799258449031044243969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810341077305126463113225550102477660882944 rfl
  have hInt18 : (1618086413573653839524799258449031044243969 : Int) * 1099511627776 < ((1127212678112 : Int)+1) * 1578322228818132263465305328127000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767981151513005800352079778024522364117055 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK)) = N3.frac (1127212678112) 1099511627776 := root129_rdn_cert (1127212678112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P01LogDown = N3.frac (35225396191) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127212678112 : Int) * 34359738368 = (35225396191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK)) = q11EdgeS002G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P01LogUp_exact : rup (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK) = q11EdgeS002G012082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogArgument = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := rfl
  have hInt10 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1618086413573653839524799258449031044243969 : Int) * 1 * (1578322228818132263465305328127000025000000 : Int) = (1618086413573653839524799258449031044243969 : Int) * 394580557204533065866326332031750006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK) = N3.frac (1618086413573653839524799258449031044243969) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1578322228818132263465305328127000025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127212678113 : Int)-1) * 1578322228818132263465305328127000025000000 < (1618086413573653839524799258449031044243969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810341077305126463113225550102477660882943 rfl
  have hInt18 : (1618086413573653839524799258449031044243969 : Int) * 1099511627776 ≤ (1127212678113 : Int) * 1578322228818132263465305328127000025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767981151513005800352079778024522364117056 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK)) = N3.frac (1127212678113) 1099511627776 := root129_rup_cert (1127212678113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P01LogUp = N3.frac (1127212678113) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127212678113 : Int) * 1099511627776 = (1127212678113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P01LogArgument / pow2z q11EdgeS002G012082P01LogK)) = q11EdgeS002G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P01LogY_exact : logCoordinate q11EdgeS002G012082P01LogDown = q11EdgeS002G012082P01LogY := by
  have hBridge1 : q11EdgeS002G012082P01LogDown = N3.frac (35225396191) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35225396191 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (865657823 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P01LogDown - (1 : Rat)) = N3.frac (865657823) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35225396191 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (69585134559 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P01LogDown + (1 : Rat)) = N3.frac (69585134559) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (865657823 : Int) * 34359738368 * (69585134559 : Int) = (865657823 : Int) * 34359738368 * (69585134559 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P01LogDown - (1 : Rat)) / (q11EdgeS002G012082P01LogDown + (1 : Rat))) = N3.frac (865657823) (69585134559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P01LogDown = ((q11EdgeS002G012082P01LogDown - (1 : Rat)) / (q11EdgeS002G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P01LogDown = N3.frac (865657823) (69585134559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt23 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (865657823 : Int) * 69585134559 = (865657823 : Int) * 69585134559 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P01LogDown = q11EdgeS002G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P01LogH0 : Rat := ((113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228 : Rat) / 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265)
def q11EdgeS002G012082P01LogH1 : Rat := ((7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547 : Rat) / 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065)
def q11EdgeS002G012082P01LogH2 : Rat := ((971393192029391504680709738442207382335502906866506024093527351648 : Rat) / 4856429050922740420305217707579213349230553222079813477014214111865)
def q11EdgeS002G012082P01LogH3 : Rat := ((28659482251500217869568800806411859767522495 : Rat) / 200592227592250568479330712772244253246554533)
def q11EdgeS002G012082P01LogH4 : Rat := ((657651169614002311892 : Rat) / 5918111163059499707699)
def q11EdgeS002G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P01LogP1 : Rat := ((749363466521099329 : Rat) / 4842090951594136124481)
def q11EdgeS002G012082P01LogP2 : Rat := ((561545604956518754890973138684250241 : Rat) / 23445844783509806705376317077275302327519361)
def q11EdgeS002G012082P01LogP3 : Rat := ((420801761139904711404845080666930010932482049453188289 : Rat) / 113526912878713412422719374982371221150844101295372263099033576641)
def q11EdgeS002G012082P01LogP4 : Rat := ((315333466445982620820087059078623683456270741747903641270250908308558081 : Rat) / 549707637612434014856431386472824564824378653924279304373673566556393171512975829848321)
def q11EdgeS002G012082P01LogP5 : Rat := ((236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649 : Rat) / 2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401)
def q11EdgeS002G012082P01LogP6 : Rat := ((177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521 : Rat) / 12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881)
theorem q11EdgeS002G012082P01LogH6_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 6 0 = q11EdgeS002G012082P01LogH6 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P01LogH5_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 5 1 = q11EdgeS002G012082P01LogH5 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4842090951594136124481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH6)) = q11EdgeS002G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 5 0 q11EdgeS002G012082P01LogH6 q11EdgeS002G012082P01LogH5 q11EdgeS002G012082P01LogH6_exact hBridge32
theorem q11EdgeS002G012082P01LogH4_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 4 2 = q11EdgeS002G012082P01LogH4 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH4 = N3.frac (657651169614002311892) (5918111163059499707699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53263000467535497369291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (1 : Int) * (53263000467535497369291 : Int) = (749363466521099329 : Int) * 4842090951594136124481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH5) = N3.frac (749363466521099329) (53263000467535497369291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53263000467535497369291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5918111163059499707699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53263000467535497369291 + (749363466521099329 : Int) * 9) * (5918111163059499707699 : Int) = (657651169614002311892 : Int) * 9 * 53263000467535497369291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH5)) = N3.frac (657651169614002311892) (5918111163059499707699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5918111163059499707699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5918111163059499707699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (657651169614002311892 : Int) * 5918111163059499707699 = (657651169614002311892 : Int) * 5918111163059499707699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH5)) = q11EdgeS002G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 4 1 q11EdgeS002G012082P01LogH5 q11EdgeS002G012082P01LogH4 q11EdgeS002G012082P01LogH5_exact hBridge32
theorem q11EdgeS002G012082P01LogH3_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 3 3 = q11EdgeS002G012082P01LogH3 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH3 = N3.frac (28659482251500217869568800806411859767522495) (200592227592250568479330712772244253246554533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH4 = N3.frac (657651169614002311892) (5918111163059499707699) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5918111163059499707699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28656032513178652639904387538892036178079219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (657651169614002311892 : Int) * (28656032513178652639904387538892036178079219 : Int) = (492819760223604237773323931403369920468 : Int) * 4842090951594136124481 * 5918111163059499707699 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH4) = N3.frac (492819760223604237773323931403369920468) (28656032513178652639904387538892036178079219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28656032513178652639904387538892036178079219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (200592227592250568479330712772244253246554533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28656032513178652639904387538892036178079219 + (492819760223604237773323931403369920468 : Int) * 7) * (200592227592250568479330712772244253246554533 : Int) = (28659482251500217869568800806411859767522495 : Int) * 7 * 28656032513178652639904387538892036178079219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH4)) = N3.frac (28659482251500217869568800806411859767522495) (200592227592250568479330712772244253246554533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200592227592250568479330712772244253246554533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200592227592250568479330712772244253246554533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28659482251500217869568800806411859767522495 : Int) * 200592227592250568479330712772244253246554533 = (28659482251500217869568800806411859767522495 : Int) * 200592227592250568479330712772244253246554533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH4)) = q11EdgeS002G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 3 2 q11EdgeS002G012082P01LogH4 q11EdgeS002G012082P01LogH3 q11EdgeS002G012082P01LogH4_exact hBridge32
theorem q11EdgeS002G012082P01LogH2_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 2 4 = q11EdgeS002G012082P01LogH2 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH2 = N3.frac (971393192029391504680709738442207382335502906866506024093527351648) (4856429050922740420305217707579213349230553222079813477014214111865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH3 = N3.frac (28659482251500217869568800806411859767522495) (200592227592250568479330712772244253246554533) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (200592227592250568479330712772244253246554533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971285810184548084061043541515842669846110644415962695402842822373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (28659482251500217869568800806411859767522495 : Int) * (971285810184548084061043541515842669846110644415962695402842822373 : Int) = (21476368968684123933239385272942497878452490108665738136905855 : Int) * 4842090951594136124481 * 200592227592250568479330712772244253246554533 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH3) = N3.frac (21476368968684123933239385272942497878452490108665738136905855) (971285810184548084061043541515842669846110644415962695402842822373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971285810184548084061043541515842669846110644415962695402842822373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4856429050922740420305217707579213349230553222079813477014214111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971285810184548084061043541515842669846110644415962695402842822373 + (21476368968684123933239385272942497878452490108665738136905855 : Int) * 5) * (4856429050922740420305217707579213349230553222079813477014214111865 : Int) = (971393192029391504680709738442207382335502906866506024093527351648 : Int) * 5 * 971285810184548084061043541515842669846110644415962695402842822373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH3)) = N3.frac (971393192029391504680709738442207382335502906866506024093527351648) (4856429050922740420305217707579213349230553222079813477014214111865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4856429050922740420305217707579213349230553222079813477014214111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4856429050922740420305217707579213349230553222079813477014214111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (971393192029391504680709738442207382335502906866506024093527351648 : Int) * 4856429050922740420305217707579213349230553222079813477014214111865 = (971393192029391504680709738442207382335502906866506024093527351648 : Int) * 4856429050922740420305217707579213349230553222079813477014214111865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH3)) = q11EdgeS002G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 2 3 q11EdgeS002G012082P01LogH3 q11EdgeS002G012082P01LogH2 q11EdgeS002G012082P01LogH3_exact hBridge32
theorem q11EdgeS002G012082P01LogH1_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 1 5 = q11EdgeS002G012082P01LogH1 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH1 = N3.frac (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547) (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH2 = N3.frac (971393192029391504680709738442207382335502906866506024093527351648) (4856429050922740420305217707579213349230553222079813477014214111865) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4856429050922740420305217707579213349230553222079813477014214111865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (971393192029391504680709738442207382335502906866506024093527351648 : Int) * (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) = (727926569734140732380175934306424168663719405356437171170290946126341028154919844192 : Int) * 4842090951594136124481 * 4856429050922740420305217707579213349230553222079813477014214111865 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH2) = N3.frac (727926569734140732380175934306424168663719405356437171170290946126341028154919844192) (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 + (727926569734140732380175934306424168663719405356437171170290946126341028154919844192 : Int) * 3) * (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) = (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547 : Int) * 3 * 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH2)) = N3.frac (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547) (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547 : Int) * 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 = (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547 : Int) * 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH2)) = q11EdgeS002G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 1 4 q11EdgeS002G012082P01LogH2 q11EdgeS002G012082P01LogH1 q11EdgeS002G012082P01LogH2_exact hBridge32
theorem q11EdgeS002G012082P01LogH0_exact : hsum (q11EdgeS002G012082P01LogY ^ 2) 0 6 = q11EdgeS002G012082P01LogH0 := by
  have hBridge1 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt2 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge6 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge8 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P01LogH0 = N3.frac (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228) (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P01LogH1 = N3.frac (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547) (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065) := rfl
  have hInt19 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (749363466521099329 : Int) * (7839151648080367315537049946009767811479248229066376147684663739990991934824291752866547 : Int) * (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) = (5874373853590092961867882945156880478570500274015176323679634402264255703557913732204641260690893468246963 : Int) * 4842090951594136124481 * 23515271164531899524414009310226384161931753528983059131540480347134596781388410499067065 := rfl
  have hBridge23 : ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH1) = N3.frac (5874373853590092961867882945156880478570500274015176323679634402264255703557913732204641260690893468246963) (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 + (5874373853590092961867882945156880478570500274015176323679634402264255703557913732204641260690893468246963 : Int) * 1) * (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) = (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228 : Int) * 1 * 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH1)) = N3.frac (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228) (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228 : Int) * 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 = (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228 : Int) * 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P01LogY ^ 2) * q11EdgeS002G012082P01LogH1)) = q11EdgeS002G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 0 5 q11EdgeS002G012082P01LogH1 q11EdgeS002G012082P01LogH0 q11EdgeS002G012082P01LogH1_exact hBridge32
theorem q11EdgeS002G012082P01LogP0_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P01LogP0 := by
  have hBridge1 : q11EdgeS002G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P01LogP1_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P01LogP1 := by
  have hBridge1 : q11EdgeS002G012082P01LogP1 = N3.frac (749363466521099329) (4842090951594136124481) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (749363466521099329 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 1 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP0 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (749363466521099329 : Int) * 4842090951594136124481 = (749363466521099329 : Int) * 4842090951594136124481 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP0 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 0 q11EdgeS002G012082P01LogP0 q11EdgeS002G012082P01LogP1 q11EdgeS002G012082P01LogP0_exact hBridge19
theorem q11EdgeS002G012082P01LogP2_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P01LogP2 := by
  have hBridge1 : q11EdgeS002G012082P01LogP2 = N3.frac (561545604956518754890973138684250241) (23445844783509806705376317077275302327519361) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP1 = N3.frac (749363466521099329) (4842090951594136124481) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23445844783509806705376317077275302327519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (749363466521099329 : Int) * (749363466521099329 : Int) * (23445844783509806705376317077275302327519361 : Int) = (561545604956518754890973138684250241 : Int) * 4842090951594136124481 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP1 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (561545604956518754890973138684250241) (23445844783509806705376317077275302327519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23445844783509806705376317077275302327519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23445844783509806705376317077275302327519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (561545604956518754890973138684250241 : Int) * 23445844783509806705376317077275302327519361 = (561545604956518754890973138684250241 : Int) * 23445844783509806705376317077275302327519361 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP1 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 1 q11EdgeS002G012082P01LogP1 q11EdgeS002G012082P01LogP2 q11EdgeS002G012082P01LogP1_exact hBridge19
theorem q11EdgeS002G012082P01LogP3_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P01LogP3 := by
  have hBridge1 : q11EdgeS002G012082P01LogP3 = N3.frac (420801761139904711404845080666930010932482049453188289) (113526912878713412422719374982371221150844101295372263099033576641) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP2 = N3.frac (561545604956518754890973138684250241) (23445844783509806705376317077275302327519361) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (23445844783509806705376317077275302327519361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (113526912878713412422719374982371221150844101295372263099033576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (561545604956518754890973138684250241 : Int) * (749363466521099329 : Int) * (113526912878713412422719374982371221150844101295372263099033576641 : Int) = (420801761139904711404845080666930010932482049453188289 : Int) * 23445844783509806705376317077275302327519361 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP2 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (420801761139904711404845080666930010932482049453188289) (113526912878713412422719374982371221150844101295372263099033576641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (113526912878713412422719374982371221150844101295372263099033576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (113526912878713412422719374982371221150844101295372263099033576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (420801761139904711404845080666930010932482049453188289 : Int) * 113526912878713412422719374982371221150844101295372263099033576641 = (420801761139904711404845080666930010932482049453188289 : Int) * 113526912878713412422719374982371221150844101295372263099033576641 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP2 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 2 q11EdgeS002G012082P01LogP2 q11EdgeS002G012082P01LogP3 q11EdgeS002G012082P01LogP2_exact hBridge19
theorem q11EdgeS002G012082P01LogP4_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P01LogP4 := by
  have hBridge1 : q11EdgeS002G012082P01LogP4 = N3.frac (315333466445982620820087059078623683456270741747903641270250908308558081) (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP3 = N3.frac (420801761139904711404845080666930010932482049453188289) (113526912878713412422719374982371221150844101295372263099033576641) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (113526912878713412422719374982371221150844101295372263099033576641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (420801761139904711404845080666930010932482049453188289 : Int) * (749363466521099329 : Int) * (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 : Int) = (315333466445982620820087059078623683456270741747903641270250908308558081 : Int) * 113526912878713412422719374982371221150844101295372263099033576641 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP3 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (315333466445982620820087059078623683456270741747903641270250908308558081) (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (315333466445982620820087059078623683456270741747903641270250908308558081 : Int) * 549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 = (315333466445982620820087059078623683456270741747903641270250908308558081 : Int) * 549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP3 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 3 q11EdgeS002G012082P01LogP3 q11EdgeS002G012082P01LogP4 q11EdgeS002G012082P01LogP3_exact hBridge19
theorem q11EdgeS002G012082P01LogP5_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P01LogP5 := by
  have hBridge1 : q11EdgeS002G012082P01LogP5 = N3.frac (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649) (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP4 = N3.frac (315333466445982620820087059078623683456270741747903641270250908308558081) (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (315333466445982620820087059078623683456270741747903641270250908308558081 : Int) * (749363466521099329 : Int) * (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 : Int) = (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649 : Int) * 549707637612434014856431386472824564824378653924279304373673566556393171512975829848321 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP4 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649) (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649 : Int) * 2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 = (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649 : Int) * 2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP4 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 4 q11EdgeS002G012082P01LogP4 q11EdgeS002G012082P01LogP5 q11EdgeS002G012082P01LogP4_exact hBridge19
theorem q11EdgeS002G012082P01LogP6_exact : (q11EdgeS002G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P01LogP6 := by
  have hBridge1 : q11EdgeS002G012082P01LogP6 = N3.frac (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521) (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881) := rfl
  have hBridge2 : q11EdgeS002G012082P01LogP5 = N3.frac (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649) (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401) := rfl
  have hBridge3 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hInt4 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge8 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge10 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge9.trans hBridge8
  have hInt11 : (2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236299379526076296289749759467913006151932062163171055223460737962333737021698886966627649 : Int) * (749363466521099329 : Int) * (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 : Int) = (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521 : Int) * 2661734378105355153829583514076586954323490299534485148735774327182176612859979696646682607392777321004846401 * 4842090951594136124481 := rfl
  have hBridge15 : (q11EdgeS002G012082P01LogP5 * (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521) (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521 : Int) * 12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 = (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521 : Int) * 12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 := rfl
  have hBridge19 : (q11EdgeS002G012082P01LogP5 * (q11EdgeS002G012082P01LogY ^ 2)) = q11EdgeS002G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01LogY ^ 2) 5 q11EdgeS002G012082P01LogP5 q11EdgeS002G012082P01LogP6 q11EdgeS002G012082P01LogP5_exact hBridge19
def q11EdgeS002G012082P01LogPositive : QI := ⟨((1551604622739 : Rat) / 1099511627776), ((1551604622741 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P01LogPositive_exact : logPos q11EdgeS002G012082P01LogArgument q11EdgeS002G012082P01LogK = q11EdgeS002G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P01LogArgument q11EdgeS002G012082P01LogK q11EdgeS002G012082P01LogDown q11EdgeS002G012082P01LogUp q11EdgeS002G012082P01LogY q11EdgeS002G012082P01LogH0 q11EdgeS002G012082P01LogP6 q11EdgeS002G012082P01LogPositive
    q11EdgeS002G012082P01LogDown_exact q11EdgeS002G012082P01LogUp_exact q11EdgeS002G012082P01LogY_exact q11EdgeS002G012082P01LogH0_exact q11EdgeS002G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01LogDown = N3.frac (35225396191) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G012082P01LogUp = N3.frac (1127212678113) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P01LogY = N3.frac (865657823) (69585134559) := rfl
  have hBridge7 : q11EdgeS002G012082P01LogH0 = N3.frac (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228) (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265) := rfl
  have hBridge8 : q11EdgeS002G012082P01LogP6 = N3.frac (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521) (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35225396191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35225396190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (69585134559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69585134558 rfl
  have hInt15 : (0 : Int) * 69585134559 ≤ (865657823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865657823 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G012082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (865657823 : Int) * (113868956103916005006782940429554709926538988869249213205576248074973152694713800492506960624173942958675565228 : Int) * (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) = (98571552648198490669028820445787015054404231029175505548001986369089200145152532142399903346269136634933268758564978644 : Int) * 69585134559 * 113863081730062414913821072546609553046060418368975198029252568440570888439010242578774755982913252065207318265 := rfl
  have hBridge21 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0) = N3.frac (98571552648198490669028820445787015054404231029175505548001986369089200145152532142399903346269136634933268758564978644) (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (98571552648198490669028820445787015054404231029175505548001986369089200145152532142399903346269136634933268758564978644 : Int) * (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) = (197143105296396981338057640891574030108808462058351011096003972738178400290305064284799806692538273269866537517129957288 : Int) * 1 * 7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) = N3.frac (197143105296396981338057640891574030108808462058351011096003972738178400290305064284799806692538273269866537517129957288) (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (896838261210470221628277967674078190286476983056227480082932188443798916788301915937479544732384447544807887298553183817421407518498182224479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (865657823 : Int) * (177074122178445418882284516026935395313131997235265989139944668503539522233329732781724069824427947286747521 : Int) * (896838261210470221628277967674078190286476983056227480082932188443798916788301915937479544732384447544807887298553183817421407518498182224479 : Int) = (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 69585134559 * 12888359947770985262804799740217431147074215188573771944883998804308454521045771625199330739895658804697201782679866468308820842881 := rfl
  have hBridge31 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) = N3.frac (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783) (896838261210470221628277967674078190286476983056227480082932188443798916788301915937479544732384447544807887298553183817421407518498182224479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (69585134559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (865657823 : Int) * (865657823 : Int) * (4842090951594136124481 : Int) = (749363466521099329 : Int) * 69585134559 * 69585134559 := rfl
  have hBridge36 : (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) = N3.frac (749363466521099329) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G012082P01LogY ^ 2) = (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogY) := pow_two q11EdgeS002G012082P01LogY
  have hBridge38 : (q11EdgeS002G012082P01LogY ^ 2) = N3.frac (749363466521099329) (4842090951594136124481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4842090951594136124481 - (749363466521099329 : Int) * 1) * (4842090951594136124481 : Int) = (4841341588127615025152 : Int) * 1 * 4842090951594136124481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2)) = N3.frac (4841341588127615025152) (4842090951594136124481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (896838261210470221628277967674078190286476983056227480082932188443798916788301915937479544732384447544807887298553183817421407518498182224479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4842090951594136124481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (896699466248738208917010225407716904315472950649729140308854764067061576749888206971188203262244470746145647414250899911820759308883793543168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4841341588127615025152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 4842090951594136124481 * (896699466248738208917010225407716904315472950649729140308854764067061576749888206971188203262244470746145647414250899911820759308883793543168 : Int) = (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 896838261210470221628277967674078190286476983056227480082932188443798916788301915937479544732384447544807887298553183817421407518498182224479 * (4841341588127615025152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))) = N3.frac (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783) (896699466248738208917010225407716904315472950649729140308854764067061576749888206971188203262244470746145647414250899911820759308883793543168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (896699466248738208917010225407716904315472950649729140308854764067061576749888206971188203262244470746145647414250899911820759308883793543168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * (448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 : Int) = (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 1 * 896699466248738208917010225407716904315472950649729140308854764067061576749888206971188203262244470746145647414250899911820759308883793543168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2)))) = N3.frac (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783) (448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G012082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G012082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1127212678113 : Int) * 34359738368 - (35225396191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127212678112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35225396191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1127212678112 : Int) = (1 : Int) * 1099511627776 * (35225396191 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) / q11EdgeS002G012082P01LogDown) = N3.frac (1) (1127212678112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((197143105296396981338057640891574030108808462058351011096003972738178400290305064284799806692538273269866537517129957288 : Int) * 448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 - (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135) * (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) = (4294967015178306875927377416345250198221490517029438897645759443169006508289609671001793599923432670223509227731749562394662617356648515573537 : Int) * 7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 * 448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) = N3.frac (4294967015178306875927377416345250198221490517029438897645759443169006508289609671001793599923432670223509227731749562394662617356648515573537) (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4294967015178306875927377416345250198221490517029438897645759443169006508289609671001793599923432670223509227731749562394662617356648515573537 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) * (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Int) = (23230522074560908051907023014997960645310982017625660318240521559926975679146615283564666471574744006704563194155806452772261481139873225623876441258086368081 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogK : Rat) * L2.lo)) = N3.frac (23230522074560908051907023014997960645310982017625660318240521559926975679146615283564666471574744006704563194155806452772261481139873225623876441258086368081) (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((197143105296396981338057640891574030108808462058351011096003972738178400290305064284799806692538273269866537517129957288 : Int) * 448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 + (153285599114629078833961507410485503668410248038322374984826144077230690610964314520998992470914289068604615779506783 : Int) * 7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135) * (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) = (4294967015178306875927495446256568462612192667390144971483584119059996016518347987132733067555203112745690396955952166397245442910798735796447 : Int) * 7923177863488807657246727722005526547944962537048974465799211593133482066806705194623272552423408949781735883701563420135 * 448349733124369104458505112703858452157736475324864570154427382033530788374944103485594101631122235373072823707125449955910379654441896771584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) = N3.frac (4294967015178306875927495446256568462612192667390144971483584119059996016518347987132733067555203112745690396955952166397245442910798735796447) (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127212678112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4294967015178306875927495446256568462612192667390144971483584119059996016518347987132733067555203112745690396955952166397245442910798735796447 : Int) * 1127212678112 + (1 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) * (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) = (4294967015331440930045835562331159290972829089636220226954151520624256095846263623510650854395094330684878838384610345210980877321772533868767 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 * 1127212678112 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) / q11EdgeS002G012082P01LogDown)) = N3.frac (4294967015331440930045835562331159290972829089636220226954151520624256095846263623510650854395094330684878838384610345210980877321772533868767) (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4294967015331440930045835562331159290972829089636220226954151520624256095846263623510650854395094330684878838384610345210980877321772533868767 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840) * (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Int) = (23230522074575512053377940472625416671691939383557052257162435580794837932962796756025859171152110704029819262281419179370389259595570343883428537847548673199 : Int) * 172614647252882105216524468390985504080728543000072859509454542082909353524353479841953729127982060618633037127243298233025496166960130257059840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) / q11EdgeS002G012082P01LogDown)) + ((q11EdgeS002G012082P01LogK : Rat) * L2.hi)) = N3.frac (23230522074575512053377940472625416671691939383557052257162435580794837932962796756025859171152110704029819262281419179370389259595570343883428537847548673199) (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1551604622739 : Int) * 16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 ≤ (23230522074560908051907023014997960645310982017625660318240521559926975679146615283564666471574744006704563194155806452772261481139873225623876441258086368081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873171964581921646244004420287516653242089478945806046139150627840983435426494885680576224460780470020748372548738434541343470249988082776587891536199417856 rfl
  have hInt114 : (23230522074560908051907023014997960645310982017625660318240521559926975679146615283564666471574744006704563194155806452772261481139873225623876441258086368081 : Int) * 1099511627776 < ((1551604622739 : Int)+1) * 16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14588643607477910470505231533137461992152096827060898237523124885131786637925697024295784967096346587878062693815864439549375387225305101223412108463800582143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogK : Rat) * L2.lo))) = N3.frac (1551604622739) 1099511627776 := root129_rdn_cert (1551604622739 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1551604622741 : Int)-1) * 16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 < (23230522074575512053377940472625416671691939383557052257162435580794837932962796756025859171152110704029819262281419179370389259595570343883428537847548673199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468625821853641689594451022849769712329940274417557404417334013645972036492805078422419656649058192935935565473260244316866611167192680529865000421555175423 rfl
  have hInt118 : (23230522074575512053377940472625416671691939383557052257162435580794837932962796756025859171152110704029819262281419179370389259595570343883428537847548673199 : Int) * 1099511627776 ≤ (1551604622741 : Int) * 16461815572059832116749235953424978645394186306006704283662275512972770073352191909976361191557127057898811066364602874090718857475293184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14993189750206190427154784930575208933064246031589146879244941499326798036859386831553941534908068864962875500891342629773852246308100503470134999578444824576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) / q11EdgeS002G012082P01LogDown)) + ((q11EdgeS002G012082P01LogK : Rat) * L2.hi))) = N3.frac (1551604622741) 1099511627776 := root129_rup_cert (1551604622741 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G012082P01LogPositive.lo = N3.frac (1551604622739) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G012082P01LogPositive.hi = N3.frac (1551604622741) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1551604622739 : Int) * 1099511627776 = (1551604622739 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogK : Rat) * L2.lo))) = q11EdgeS002G012082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1551604622741 : Int) * 1099511627776 = (1551604622741 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G012082P01LogY * q11EdgeS002G012082P01LogP6) / ((1 : Rat) - (q11EdgeS002G012082P01LogY ^ 2))))) + ((q11EdgeS002G012082P01LogUp - q11EdgeS002G012082P01LogDown) / q11EdgeS002G012082P01LogDown)) + ((q11EdgeS002G012082P01LogK : Rat) * L2.hi))) = q11EdgeS002G012082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G012082P01LogValue : QI := ⟨((1551604622739 : Rat) / 1099511627776), ((1551604622741 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P01LogValue_exact : logI q11EdgeS002G012082P01LogArgument = q11EdgeS002G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P01LogArgument q11EdgeS002G012082P01LogK q11EdgeS002G012082P01LogPositive q11EdgeS002G012082P01LogValue q11EdgeS002G012082P01LogK_exact q11EdgeS002G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01LogArgument = N3.frac (1618086413573653839524799258449031044243969) (394580557204533065866326332031750006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394580557204533065866326332031750006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394580557204533065866326332031750006249999 rfl
  have hInt7 : (0 : Int) * 394580557204533065866326332031750006250000 < (1618086413573653839524799258449031044243969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1618086413573653839524799258449031044243968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P01LogPositive.lo = N3.frac (1551604622739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082P01LogPositive.hi = N3.frac (1551604622741) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P01LogValue.lo = N3.frac (1551604622739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082P01LogValue.hi = N3.frac (1551604622741) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1551604622739 : Int) * 1099511627776 = (1551604622739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082P01LogPositive.lo = q11EdgeS002G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1551604622741 : Int) * 1099511627776 = (1551604622741 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P01LogPositive.hi = q11EdgeS002G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P01AtanMagnitude : Rat := ((1267967219279789240063 : Rat) / 101713049337500000000)
def q11EdgeS002G012082P01AtanReduced : Rat := ((101713049337500000000 : Rat) / 1267967219279789240063)
def q11EdgeS002G012082P01AtanRatio : Rat := ((101713049337500000000 : Rat) / 1267967219279789240063)
def q11EdgeS002G012082P01AtanDown : Rat := ((44099988841 : Rat) / 549755813888)
def q11EdgeS002G012082P01AtanUp : Rat := ((88199977683 : Rat) / 1099511627776)
def q11EdgeS002G012082P01AtanIndex : Nat := 0
theorem q11EdgeS002G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P01AtanArgument = q11EdgeS002G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P01AtanArgument = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt5 : (0 : Int) * 101713049337500000000 ≤ (1267967219279789240063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267967219279789240063 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P01AtanMagnitude = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hInt8 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267967219279789240063 : Int) * 101713049337500000000 = (1267967219279789240063 : Int) * 101713049337500000000 := rfl
  have hBridge11 : q11EdgeS002G012082P01AtanArgument = q11EdgeS002G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P01AtanMagnitude = q11EdgeS002G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P01AtanMagnitude = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt5 : (1 : Int) * 101713049337500000000 < (1267967219279789240063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166254169942289240062 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (101713049337500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 101713049337500000000 * (1267967219279789240063 : Int) = (101713049337500000000 : Int) * 1 * (1267967219279789240063 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P01AtanMagnitude) = N3.frac (101713049337500000000) (1267967219279789240063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P01AtanReduced = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hInt14 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (101713049337500000000 : Int) * 1267967219279789240063 = (101713049337500000000 : Int) * 1267967219279789240063 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P01AtanMagnitude) = q11EdgeS002G012082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P01AtanIndex_exact : atIdx q11EdgeS002G012082P01AtanReduced = q11EdgeS002G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P01AtanReduced = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1267967219279789240063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267967219279789240062 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (101713049337500000000 : Int) * 8 < (1 : Int) * 1267967219279789240063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454262824579789240062 rfl
  have hBridge13 : q11EdgeS002G012082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P01AtanIndex]
theorem q11EdgeS002G012082P01AtanRatio_exact : (q11EdgeS002G012082P01AtanReduced - (q11EdgeS002G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P01AtanReduced * ((q11EdgeS002G012082P01AtanIndex : Rat) / 4)) = q11EdgeS002G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P01AtanReduced = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((101713049337500000000 : Int) * 1 - (0 : Int) * 1267967219279789240063) * (1267967219279789240063 : Int) = (101713049337500000000 : Int) * 1267967219279789240063 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P01AtanReduced - ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (101713049337500000000) (1267967219279789240063) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101713049337500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1267967219279789240063 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P01AtanReduced * ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P01AtanReduced * ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (101713049337500000000 : Int) * 1 * (1267967219279789240063 : Int) = (101713049337500000000 : Int) * 1267967219279789240063 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P01AtanReduced - ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P01AtanReduced * ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (101713049337500000000) (1267967219279789240063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P01AtanRatio = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hInt35 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1267967219279789240063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (101713049337500000000 : Int) * 1267967219279789240063 = (101713049337500000000 : Int) * 1267967219279789240063 := rfl
  have hBridge38 : ((q11EdgeS002G012082P01AtanReduced - ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P01AtanReduced * ((q11EdgeS002G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P01AtanDown_exact : rdn q11EdgeS002G012082P01AtanRatio = q11EdgeS002G012082P01AtanDown := by
  have hBridge1 : q11EdgeS002G012082P01AtanRatio = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hInt2 : 0 < (1267967219279789240063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88199977682 : Int) * 1267967219279789240063 ≤ (101713049337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1150212311179659726034 rfl
  have hInt4 : (101713049337500000000 : Int) * 1099511627776 < ((88199977682 : Int)+1) * 1267967219279789240063 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117754908100129514028 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P01AtanRatio) = N3.frac (88199977682) 1099511627776 := root129_rdn_cert (88199977682 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88199977682 : Int) * 549755813888 = (44099988841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P01AtanRatio) = q11EdgeS002G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P01AtanUp_exact : rup q11EdgeS002G012082P01AtanRatio = q11EdgeS002G012082P01AtanUp := by
  have hBridge1 : q11EdgeS002G012082P01AtanRatio = N3.frac (101713049337500000000) (1267967219279789240063) := rfl
  have hInt2 : 0 < (1267967219279789240063 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88199977683 : Int)-1) * 1267967219279789240063 < (101713049337500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150212311179659726033 rfl
  have hInt4 : (101713049337500000000 : Int) * 1099511627776 ≤ (88199977683 : Int) * 1267967219279789240063 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117754908100129514029 rfl
  have hBridge5 : (rup q11EdgeS002G012082P01AtanRatio) = N3.frac (88199977683) 1099511627776 := root129_rup_cert (88199977683 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P01AtanUp = N3.frac (88199977683) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88199977683 : Int) * 1099511627776 = (88199977683 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P01AtanRatio) = q11EdgeS002G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P01AtanH0 : Rat := ((8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G012082P01AtanH1 : Rat := ((9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G012082P01AtanH2 : Rat := ((19044143717162764272249835284704941334826622708466828436060614115423534517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G012082P01AtanH3 : Rat := ((8998020415464973250524058367103022338832381115679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G012082P01AtanH4 : Rat := ((3307042722798243309732455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P01AtanP1 : Rat := ((1944809015776324523281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G012082P01AtanP2 : Rat := ((3782282107844876088487612121877471911004961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G012082P01AtanP3 : Rat := ((7355816343546195592735575030144247550722291114527809405950997041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G012082P01AtanP4 : Rat := ((14305657943323478873951503644365057899002521705467015717601197504067260197300966611521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G012082P01AtanP5 : Rat := ((27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G012082P01AtanP6 : Rat := ((54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G012082P01AtanH6_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 6 0 = q11EdgeS002G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P01AtanH5_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 5 1 = q11EdgeS002G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1944809015776324523281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH6)) = q11EdgeS002G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 5 0 q11EdgeS002G012082P01AtanH6 q11EdgeS002G012082P01AtanH5 q11EdgeS002G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c56d3fb066e10697 : q11EdgeS002G012082P01AtanH4 = N3.frac (3307042722798243309732455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanH4_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 4 2 = q11EdgeS002G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH4 = N3.frac (3307042722798243309732455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c56d3fb066e10697
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1944809015776324523281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1944809015776324523281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH5) = N3.frac (-1944809015776324523281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1944809015776324523281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307042722798243309732455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH5)) = N3.frac (3307042722798243309732455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307042722798243309732455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307042722798243309732455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH5)) = q11EdgeS002G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 4 1 q11EdgeS002G012082P01AtanH5 q11EdgeS002G012082P01AtanH4 q11EdgeS002G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5d3c7f3e82c416d8 : q11EdgeS002G012082P01AtanH3 = N3.frac (8998020415464973250524058367103022338832381115679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanH3_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 3 3 = q11EdgeS002G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH3 = N3.frac (8998020415464973250524058367103022338832381115679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5d3c7f3e82c416d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH4 = N3.frac (3307042722798243309732455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c56d3fb066e10697
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1944809015776324523281 : Int) * (3307042722798243309732455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6431566502855507980177362189854120755528784855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH4) = N3.frac (-6431566502855507980177362189854120755528784855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6431566502855507980177362189854120755528784855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8998020415464973250524058367103022338832381115679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH4)) = N3.frac (8998020415464973250524058367103022338832381115679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8998020415464973250524058367103022338832381115679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8998020415464973250524058367103022338832381115679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH4)) = q11EdgeS002G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 3 2 q11EdgeS002G012082P01AtanH4 q11EdgeS002G012082P01AtanH3 q11EdgeS002G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_70e0ded9eb94d333 : q11EdgeS002G012082P01AtanH2 = N3.frac (19044143717162764272249835284704941334826622708466828436060614115423534517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanH2_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 2 4 = q11EdgeS002G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH2 = N3.frac (19044143717162764272249835284704941334826622708466828436060614115423534517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70e0ded9eb94d333
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH3 = N3.frac (8998020415464973250524058367103022338832381115679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5d3c7f3e82c416d8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1944809015776324523281 : Int) * (8998020415464973250524058367103022338832381115679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17499431228135709303861593105394643873570272477896618969980606589622799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH3) = N3.frac (-17499431228135709303861593105394643873570272477896618969980606589622799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17499431228135709303861593105394643873570272477896618969980606589622799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19044143717162764272249835284704941334826622708466828436060614115423534517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH3)) = N3.frac (19044143717162764272249835284704941334826622708466828436060614115423534517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19044143717162764272249835284704941334826622708466828436060614115423534517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19044143717162764272249835284704941334826622708466828436060614115423534517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH3)) = q11EdgeS002G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 2 3 q11EdgeS002G012082P01AtanH3 q11EdgeS002G012082P01AtanH2 q11EdgeS002G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef6ab3525a2c13d9 : q11EdgeS002G012082P01AtanH1 = N3.frac (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanH1_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 1 5 = q11EdgeS002G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH1 = N3.frac (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef6ab3525a2c13d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH2 = N3.frac (19044143717162764272249835284704941334826622708466828436060614115423534517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_70e0ded9eb94d333
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1944809015776324523281 : Int) * (19044143717162764272249835284704941334826622708466828436060614115423534517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-37037222398878189971512628265497793797746285797934354447846793046138711514601545698318073590277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH2) = N3.frac (-37037222398878189971512628265497793797746285797934354447846793046138711514601545698318073590277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-37037222398878189971512628265497793797746285797934354447846793046138711514601545698318073590277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH2)) = N3.frac (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH2)) = q11EdgeS002G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 1 4 q11EdgeS002G012082P01AtanH2 q11EdgeS002G012082P01AtanH1 q11EdgeS002G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9cf6bc49a434740b : q11EdgeS002G012082P01AtanH0 = N3.frac (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanH0_exact : hsum (-q11EdgeS002G012082P01AtanDown ^ 2) 0 6 = q11EdgeS002G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge8 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (-1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P01AtanH0 = N3.frac (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cf6bc49a434740b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P01AtanH1 = N3.frac (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef6ab3525a2c13d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1944809015776324523281 : Int) * (9599935537322415345834151710116661160757424508428370134961657335995516691909772810850592904580603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18670041183856167705692755617262725902786751292693853406617198077944891124589499666544255425771993429300782745214518443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH1) = N3.frac (-18670041183856167705692755617262725902786751292693853406617198077944891124589499666544255425771993429300782745214518443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18670041183856167705692755617262725902786751292693853406617198077944891124589499666544255425771993429300782745214518443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH1)) = N3.frac (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P01AtanDown ^ 2)) * q11EdgeS002G012082P01AtanH1)) = q11EdgeS002G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P01AtanDown ^ 2) 0 5 q11EdgeS002G012082P01AtanH1 q11EdgeS002G012082P01AtanH0 q11EdgeS002G012082P01AtanH1_exact hBridge33
theorem q11EdgeS002G012082P01AtanP0_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e98f8bdb9ea28e4e : q11EdgeS002G012082P01AtanP1 = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP1_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP1 = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e98f8bdb9ea28e4e
  have hBridge2 : q11EdgeS002G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP0 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1944809015776324523281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1944809015776324523281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP0 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 0 q11EdgeS002G012082P01AtanP0 q11EdgeS002G012082P01AtanP1 q11EdgeS002G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1d3cb3b300d5213 : q11EdgeS002G012082P01AtanP2 = N3.frac (3782282107844876088487612121877471911004961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP2_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP2 = N3.frac (3782282107844876088487612121877471911004961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1d3cb3b300d5213
  have hBridge2 : q11EdgeS002G012082P01AtanP1 = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e98f8bdb9ea28e4e
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1944809015776324523281 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3782282107844876088487612121877471911004961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP1 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (3782282107844876088487612121877471911004961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3782282107844876088487612121877471911004961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3782282107844876088487612121877471911004961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP1 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 1 q11EdgeS002G012082P01AtanP1 q11EdgeS002G012082P01AtanP2 q11EdgeS002G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_198d453779bb6adf : q11EdgeS002G012082P01AtanP3 = N3.frac (7355816343546195592735575030144247550722291114527809405950997041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP3_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP3 = N3.frac (7355816343546195592735575030144247550722291114527809405950997041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_198d453779bb6adf
  have hBridge2 : q11EdgeS002G012082P01AtanP2 = N3.frac (3782282107844876088487612121877471911004961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1d3cb3b300d5213
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3782282107844876088487612121877471911004961 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7355816343546195592735575030144247550722291114527809405950997041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP2 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (7355816343546195592735575030144247550722291114527809405950997041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7355816343546195592735575030144247550722291114527809405950997041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7355816343546195592735575030144247550722291114527809405950997041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP2 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 2 q11EdgeS002G012082P01AtanP2 q11EdgeS002G012082P01AtanP3 q11EdgeS002G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_094b66fb6504080e : q11EdgeS002G012082P01AtanP4 = N3.frac (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP4_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP4 = N3.frac (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_094b66fb6504080e
  have hBridge2 : q11EdgeS002G012082P01AtanP3 = N3.frac (7355816343546195592735575030144247550722291114527809405950997041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_198d453779bb6adf
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7355816343546195592735575030144247550722291114527809405950997041 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP3 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP3 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 3 q11EdgeS002G012082P01AtanP3 q11EdgeS002G012082P01AtanP4 q11EdgeS002G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce39e0473ef31e38 : q11EdgeS002G012082P01AtanP5 = N3.frac (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP5_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP5 = N3.frac (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce39e0473ef31e38
  have hBridge2 : q11EdgeS002G012082P01AtanP4 = N3.frac (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_094b66fb6504080e
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14305657943323478873951503644365057899002521705467015717601197504067260197300966611521 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP4 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP4 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 4 q11EdgeS002G012082P01AtanP4 q11EdgeS002G012082P01AtanP5 q11EdgeS002G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c20da17e37ad3a89 : q11EdgeS002G012082P01AtanP6 = N3.frac (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanP6_exact : (q11EdgeS002G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P01AtanP6 = N3.frac (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c20da17e37ad3a89
  have hBridge2 : q11EdgeS002G012082P01AtanP5 = N3.frac (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce39e0473ef31e38
  have hBridge3 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44099988841 : Int) * (44099988841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1944809015776324523281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P01AtanDown ^ 2) = (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanDown) := pow_two q11EdgeS002G012082P01AtanDown
  have hBridge10 : (q11EdgeS002G012082P01AtanDown ^ 2) = N3.frac (1944809015776324523281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27821772544787693858294583613961394308401901455902523061151039149141990571281341365529502569384538247320401 : Int) * (1944809015776324523281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P01AtanP5 * (q11EdgeS002G012082P01AtanDown ^ 2)) = N3.frac (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P01AtanP5 * (q11EdgeS002G012082P01AtanDown ^ 2)) = q11EdgeS002G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P01AtanDown ^ 2) 5 q11EdgeS002G012082P01AtanP5 q11EdgeS002G012082P01AtanP6 q11EdgeS002G012082P01AtanP5_exact hBridge19
def q11EdgeS002G012082P01AtanSeries : QI := ⟨((1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Rat) / (45045 * 2 ^ 507)), ((1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082P01AtanShifted : QI := ⟨((1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Rat) / (45045 * 2 ^ 507)), ((1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G012082P01AtanPositive : QI := ⟨((536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G012082P01AtanValue : QI := ⟨((1639097305465 : Rat) / 1099511627776), ((1639097305467 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_11c529340297051a : q11EdgeS002G012082P01AtanSeries.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98592ff2ce6cde45 : q11EdgeS002G012082P01AtanSeries.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanSeries_exact : atser q11EdgeS002G012082P01AtanRatio = q11EdgeS002G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P01AtanRatio q11EdgeS002G012082P01AtanDown q11EdgeS002G012082P01AtanUp q11EdgeS002G012082P01AtanH0 q11EdgeS002G012082P01AtanP6 q11EdgeS002G012082P01AtanSeries
    q11EdgeS002G012082P01AtanDown_exact q11EdgeS002G012082P01AtanUp_exact q11EdgeS002G012082P01AtanH0_exact q11EdgeS002G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01AtanDown = N3.frac (44099988841) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P01AtanUp = N3.frac (88199977683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P01AtanH0 = N3.frac (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cf6bc49a434740b
  have hBridge7 : q11EdgeS002G012082P01AtanP6 = N3.frac (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c20da17e37ad3a89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44099988841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44099988841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44099988841 : Int) * (8719118852928583542409307176990585071511696229325723599677596347247586368922631925520683429257506899075977040385224997717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (384513044117503254390186696759826013615726990714246187700032350111320919933671777107812482344949667164731100692160628740593950475997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) = N3.frac (384513044117503254390186696759826013615726990714246187700032350111320919933671777107812482344949667164731100692160628740593950475997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44099988841 : Int) * (54108034079981322584336159393999313704722681766989024651279403272922462056668376479403571030329629633319531738638336581990755681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) = N3.frac (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat)) = N3.frac (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((384513044117503254390186696759826013615726990714246187700032350111320919933671777107812482344949667164731100692160628740593950475997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) - ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat))) = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((384513044117503254390186696759826013615726990714246187700032350111320919933671777107812482344949667164731100692160628740593950475997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2386163699135624027457645910668167056739928634923810149290895600709019454157321312379284348773087539381054271461295971800594407097257355721 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1510755177789881507367414868053247876868204316356229641295343240616209208581099685213349727393938535600414248393957176195655085960624875214809345647138460049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) + ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat))) = N3.frac (1510755177789881507367414868053247876868204316356229641295343240616209208581099685213349727393938535600414248393957176195655085960624875214809345647138460049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88199977683 : Int) * 549755813888 - (44099988841 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G012082P01AtanUp - q11EdgeS002G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1510755177789881507367414868053247876868204316356229641295343240616209208581099685213349727393938535600414248393957176195655085960624875214809345647138460049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) + ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P01AtanUp - q11EdgeS002G012082P01AtanDown)) = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P01AtanSeries.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11c529340297051a
  have hBridge52 : q11EdgeS002G012082P01AtanSeries.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98592ff2ce6cde45
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) - ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat))) = q11EdgeS002G012082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanH0) + ((q11EdgeS002G012082P01AtanDown * q11EdgeS002G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P01AtanUp - q11EdgeS002G012082P01AtanDown)) = q11EdgeS002G012082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9898e85ecc300879 : q11EdgeS002G012082P01AtanShifted.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c7460e364af6f0 : q11EdgeS002G012082P01AtanShifted.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanShifted_exact : atanS q11EdgeS002G012082P01AtanReduced = q11EdgeS002G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P01AtanReduced q11EdgeS002G012082P01AtanRatio q11EdgeS002G012082P01AtanIndex q11EdgeS002G012082P01AtanSeries q11EdgeS002G012082P01AtanShifted
    q11EdgeS002G012082P01AtanIndex_exact q11EdgeS002G012082P01AtanRatio_exact q11EdgeS002G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01AtanSeries.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_11c529340297051a
  have hBridge5 : q11EdgeS002G012082P01AtanSeries.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98592ff2ce6cde45
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P01AtanSeries.lo) = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P01AtanSeries.hi) = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P01AtanShifted.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9898e85ecc300879
  have hBridge17 : q11EdgeS002G012082P01AtanShifted.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02c7460e364af6f0
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P01AtanSeries.lo) = q11EdgeS002G012082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P01AtanSeries.hi) = q11EdgeS002G012082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b532b73fd1340a4f : q11EdgeS002G012082P01AtanPositive.lo = N3.frac (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d4994f52aecaee7 : q11EdgeS002G012082P01AtanPositive.hi = N3.frac (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P01AtanPositive_exact : atanP q11EdgeS002G012082P01AtanMagnitude = q11EdgeS002G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P01AtanMagnitude q11EdgeS002G012082P01AtanReduced q11EdgeS002G012082P01AtanShifted q11EdgeS002G012082P01AtanPositive
    q11EdgeS002G012082P01AtanReduced_exact q11EdgeS002G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01AtanMagnitude = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt7 : (1 : Int) * 101713049337500000000 < (1267967219279789240063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1166254169942289240062 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P01AtanShifted.lo = N3.frac (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9898e85ecc300879
  have hBridge24 : q11EdgeS002G012082P01AtanShifted.hi = N3.frac (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02c7460e364af6f0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1510755177807046932593120906879246906069380241190512551858861749587211494377770201567736487935725545904673891440941356385152615419648978494164025921994641809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P01AtanShifted.hi) = N3.frac (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1510755177789864971252979858178737595382043385958526433589903218611874622674586771708532417157243747159877250897309265489553859179540297095568161653663313519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P01AtanShifted.lo) = N3.frac (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P01AtanPositive.lo = N3.frac (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b532b73fd1340a4f
  have hBridge46 : q11EdgeS002G012082P01AtanPositive.hi = N3.frac (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d4994f52aecaee7
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P01AtanShifted.hi) = q11EdgeS002G012082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P01AtanShifted.lo) = q11EdgeS002G012082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P01AtanValue_exact : atanI q11EdgeS002G012082P01AtanArgument = q11EdgeS002G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P01AtanArgument q11EdgeS002G012082P01AtanMagnitude q11EdgeS002G012082P01AtanPositive q11EdgeS002G012082P01AtanValue
    q11EdgeS002G012082P01AtanMagnitude_exact q11EdgeS002G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01AtanArgument = N3.frac (1267967219279789240063) (101713049337500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (101713049337500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101713049337499999999 rfl
  have hInt7 : (0 : Int) * 101713049337500000000 ≤ (1267967219279789240063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267967219279789240063 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P01AtanPositive.lo = N3.frac (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b532b73fd1340a4f
  have hBridge10 : q11EdgeS002G012082P01AtanPositive.hi = N3.frac (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0d4994f52aecaee7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1639097305465 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140120076291369838788546417085349111667478405331773740815571759254075914489838949524245765292667494704128477606947673932960913394514033300758452914842705742201263275114496 rfl
  have hInt13 : (536647839252898962741323069320458662391668200695845669598340981074404496440480192447114546301272015838590096394277774895857635123611604759729934734547281011479581780569971 : Int) * 1099511627776 < ((1639097305465 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219864982138028868571668743787695819513182339209265940439982097376515752646510086913051357043319694648561196920703555067552249010538231176993459988632494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P01AtanPositive.lo) = N3.frac (1639097305465) 1099511627776 := root129_rdn_cert (1639097305465 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1639097305467 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140466865725004724915769488990705004287095867610734234887627844147740692036067140754638722923466422132039480683458472415438998715548731920064669683107647210190240871350271 rfl
  have hInt17 : (536647839253226682647834547207753920063588463955044613856237054629250366990754838062726078374641478434579618515350107595848293660131328369152740267266728130415277380243597 : Int) * 1099511627776 ≤ (1639097305467 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219518192704393982444445671882339926893564876930305446367926012482850975100281895682658399412520767220650193844192756585074163689503532557687243220367552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G012082P01AtanPositive.hi) = N3.frac (1639097305467) 1099511627776 := root129_rup_cert (1639097305467 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P01AtanValue.lo = N3.frac (1639097305465) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082P01AtanValue.hi = N3.frac (1639097305467) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639097305465 : Int) * 1099511627776 = (1639097305465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P01AtanPositive.lo) = q11EdgeS002G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639097305467 : Int) * 1099511627776 = (1639097305467 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P01AtanPositive.hi) = q11EdgeS002G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P01 : EV := ⟨⟨((-388016722493 : Rat) / 1099511627776), ((-194008361245 : Rat) / 549755813888)⟩, ⟨((1551604622739 : Rat) / 2199023255552), ((1551604622741 : Rat) / 2199023255552)⟩, ⟨((1639097305465 : Rat) / 1099511627776), ((1639097305467 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082P01AtU_exact : edge q11EdgeS002G012082P01U q11EdgeS002G012082Y = q11EdgeS002G012082P01 := by
  refine q11Edge082_exact q11EdgeS002G012082P01U q11EdgeS002G012082Y q11EdgeS002G012082P01LogArgument q11EdgeS002G012082P01AtanArgument q11EdgeS002G012082P01LogValue q11EdgeS002G012082P01AtanValue q11EdgeS002G012082P01
    q11EdgeS002G012082P01LogArgument_exact q11EdgeS002G012082P01AtanArgument_exact q11EdgeS002G012082P01LogValue_exact q11EdgeS002G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P01U = N3.frac (1267967219279789240063) (628156475095603122500) := rfl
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
  have hInt18 : (0 : Int) * 628156475095603122500 ≤ (1267967219279789240063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267967219279789240063 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P01LogValue.lo = N3.frac (1551604622739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082P01LogValue.hi = N3.frac (1551604622741) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1551604622739 : Int) * (2199023255552 : Int) = (1551604622739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) = N3.frac (1551604622739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1551604622741 : Int) * (2199023255552 : Int) = (1551604622741 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) = N3.frac (1551604622741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P01AtanValue.lo = N3.frac (1639097305465) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082P01AtanValue.hi = N3.frac (1639097305467) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1551604622739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647418632813 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-647418632813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1267967219279789240063 : Int) * (-647418632813 : Int) * (1381330696860801988880886661120000 : Int) = (-820905603557822524324375705987219 : Int) * 628156475095603122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-820905603557822524324375705987219) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1639097305465 : Int) * (4316658427690006215252770816 : Int) = (1041984906873280333621484375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.lo) = N3.frac (1041984906873280333621484375) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (106256207450830922221606666240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-820905603557822524324375705987219 : Int) * 4316658427690006215252770816 + (1041984906873280333621484375 : Int) * 1381330696860801988880886661120000) * (106256207450830922221606666240000 : Int) = (-37497725642951755197346208152863 : Int) * 1381330696860801988880886661120000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.lo)) = N3.frac (-37497725642951755197346208152863) (106256207450830922221606666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1551604622741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-647418632811 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-647418632811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628156475095603122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1267967219279789240063 : Int) * (-647418632811 : Int) * (1381330696860801988880886661120000 : Int) = (-820905603555286589885816127507093 : Int) * 628156475095603122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-820905603555286589885816127507093) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1639097305467 : Int) * (4316658427690006215252770816 : Int) = (1041984906874551746738203125 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.hi) = N3.frac (1041984906874551746738203125) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (106256207450830922221606666240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-820905603555286589885816127507093 : Int) * 4316658427690006215252770816 + (1041984906874551746738203125 : Int) * 1381330696860801988880886661120000) * (106256207450830922221606666240000 : Int) = (-37497725642725386994583932885161 : Int) * 1381330696860801988880886661120000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.hi)) = N3.frac (-37497725642725386994583932885161) (106256207450830922221606666240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (106256207450830922221606666240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-388016722493 : Int) * 106256207450830922221606666240000 ≤ (-37497725642951755197346208152863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27960351454023421469232371597312 rfl
  have hInt80 : (-37497725642951755197346208152863 : Int) * 1099511627776 < ((-388016722493 : Int)+1) * 106256207450830922221606666240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78295855996807500752374294642687 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.lo))) = N3.frac (-388016722493) 1099511627776 := root129_rdn_cert (-388016722493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (106256207450830922221606666240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-388016722490 : Int)-1) * 106256207450830922221606666240000 < (-37497725642725386994583932885161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64342407648238476182431218008063 rfl
  have hInt84 : (-37497725642725386994583932885161 : Int) * 1099511627776 ≤ (-388016722490 : Int) * 106256207450830922221606666240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41913799802592446039175448231936 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.hi))) = N3.frac (-388016722490) 1099511627776 := root129_rup_cert (-388016722490 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P01.g.lo = N3.frac (-388016722493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-388016722493 : Int) * 1099511627776 = (-388016722493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.lo))) = q11EdgeS002G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P01.g.hi = N3.frac (-194008361245) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-388016722490 : Int) * 549755813888 = (-194008361245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P01AtanValue.hi))) = q11EdgeS002G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P01.l.lo = N3.frac (1551604622739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1551604622739 : Int) * 2199023255552 = (1551604622739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.lo) = q11EdgeS002G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P01.l.hi = N3.frac (1551604622741) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1551604622741 : Int) * 2199023255552 = (1551604622741 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P01LogValue.hi) = q11EdgeS002G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P01.a.lo = N3.frac (1639097305465) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639097305465 : Int) * 1099511627776 = (1639097305465 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082P01AtanValue.lo = q11EdgeS002G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P01.a.hi = N3.frac (1639097305467) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639097305467 : Int) * 1099511627776 = (1639097305467 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082P01AtanValue.hi = q11EdgeS002G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P01_exact : edge (q11EdgeS002G012082X - pinnedEdge 1) q11EdgeS002G012082Y = q11EdgeS002G012082P01 := by
  rw [q11EdgeS002G012082P01U_exact]
  exact q11EdgeS002G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
