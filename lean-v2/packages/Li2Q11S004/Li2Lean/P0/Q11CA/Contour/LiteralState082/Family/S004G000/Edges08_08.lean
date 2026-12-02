/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082P08U : Rat := ((213248496175318316831 : Rat) / 212877805902500845000)
def q11EdgeS004G000082P08LogArgument : Rat := ((58981421507695687054560984568454897882561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082P08AtanArgument : Rat := ((213248496175318316831 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082P08U_exact : q11EdgeS004G000082X - pinnedEdge 8 = q11EdgeS004G000082P08U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (40 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (213248496175318316831 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 8) = N3.frac (213248496175318316831) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P08U = N3.frac (213248496175318316831) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (213248496175318316831 : Int) * 212877805902500845000 = (213248496175318316831 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 8) = q11EdgeS004G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P08LogArgument_exact : q11EdgeS004G000082P08U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P08LogArgument := by
  have hBridge1 : q11EdgeS004G000082P08U = N3.frac (213248496175318316831) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (213248496175318316831 : Int) * (213248496175318316831 : Int) * (45316960245862823602998225225714025000000 : Int) = (45474921121034750801660984568454897882561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082P08U * q11EdgeS004G000082P08U) = N3.frac (45474921121034750801660984568454897882561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08U ^ 2) = (q11EdgeS004G000082P08U * q11EdgeS004G000082P08U) := pow_two q11EdgeS004G000082P08U
  have hBridge8 : (q11EdgeS004G000082P08U ^ 2) = N3.frac (45474921121034750801660984568454897882561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((45474921121034750801660984568454897882561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P08U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P08LogArgument = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 = (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P08U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P08AtanArgument_exact : q11EdgeS004G000082P08U / q11EdgeS004G000082Y = q11EdgeS004G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P08U = N3.frac (213248496175318316831) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (213248496175318316831 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (213248496175318316831 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P08U / q11EdgeS004G000082Y) = N3.frac (213248496175318316831) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P08AtanArgument = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213248496175318316831 : Int) * 116217470230000000000 = (213248496175318316831 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P08U / q11EdgeS004G000082Y) = q11EdgeS004G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P08LogK : Int := 0
def q11EdgeS004G000082P08LogDown : Rat := ((715524148339 : Rat) / 549755813888)
def q11EdgeS004G000082P08LogUp : Rat := ((1431048296679 : Rat) / 1099511627776)
def q11EdgeS004G000082P08LogY : Rat := ((165768334451 : Rat) / 1265279962227)
theorem q11EdgeS004G000082P08LogK_exact : logRed q11EdgeS004G000082P08LogArgument = q11EdgeS004G000082P08LogK := by
  have hBridge1 : q11EdgeS004G000082P08LogArgument = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13044047355735576029515875614345734415041 : Int) * 58981421507695687054560984568454897882561 + (-16977229961606287434083046076681783677634 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P08LogArgument.num = (58981421507695687054560984568454897882561 : Int) ∧ q11EdgeS004G000082P08LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (13044047355735576029515875614345734415041) (-16977229961606287434083046076681783677634) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 58981421507695687054560984568454897882561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (58981421507695687054560984568454897882561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 58981421507695687054560984568454897882561 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58981421507695687054560984568454897882561 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P08LogArgument / pow2z (0 : Int)) = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (58981421507695687054560984568454897882561 : Int) * 3 ≤ (4 : Int) * 45316960245862823602998225225714025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4323576460364233248309947197491406352317 rfl
  have hBridge42 : (q11EdgeS004G000082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt45 : (2 : Int) * 45316960245862823602998225225714025000000 ≤ (58981421507695687054560984568454897882561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86310344031361413957686503253936643647683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 58981421507695687054560984568454897882561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G000082P08LogDown_exact : rdn (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK) = q11EdgeS004G000082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogArgument = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58981421507695687054560984568454897882561 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK) = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45316960245862823602998225225714025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1431048296678 : Int) * 45316960245862823602998225225714025000000 ≤ (58981421507695687054560984568454897882561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227170700853964807994109508991843614336 rfl
  have hInt18 : (58981421507695687054560984568454897882561 : Int) * 1099511627776 < ((1431048296678 : Int)+1) * 45316960245862823602998225225714025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43089789545008858795004115716722181385663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK)) = N3.frac (1431048296678) 1099511627776 := root129_rdn_cert (1431048296678 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P08LogDown = N3.frac (715524148339) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431048296678 : Int) * 549755813888 = (715524148339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK)) = q11EdgeS004G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P08LogUp_exact : rup (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK) = q11EdgeS004G000082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogArgument = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58981421507695687054560984568454897882561 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (58981421507695687054560984568454897882561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK) = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45316960245862823602998225225714025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1431048296679 : Int)-1) * 45316960245862823602998225225714025000000 < (58981421507695687054560984568454897882561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227170700853964807994109508991843614335 rfl
  have hInt18 : (58981421507695687054560984568454897882561 : Int) * 1099511627776 ≤ (1431048296679 : Int) * 45316960245862823602998225225714025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43089789545008858795004115716722181385664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK)) = N3.frac (1431048296679) 1099511627776 := root129_rup_cert (1431048296679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P08LogUp = N3.frac (1431048296679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431048296679 : Int) * 1099511627776 = (1431048296679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P08LogArgument / pow2z q11EdgeS004G000082P08LogK)) = q11EdgeS004G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P08LogY_exact : logCoordinate q11EdgeS004G000082P08LogDown = q11EdgeS004G000082P08LogY := by
  have hBridge1 : q11EdgeS004G000082P08LogDown = N3.frac (715524148339) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((715524148339 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (165768334451 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P08LogDown - (1 : Rat)) = N3.frac (165768334451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((715524148339 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1265279962227 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P08LogDown + (1 : Rat)) = N3.frac (1265279962227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165768334451 : Int) * 549755813888 * (1265279962227 : Int) = (165768334451 : Int) * 549755813888 * (1265279962227 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P08LogDown - (1 : Rat)) / (q11EdgeS004G000082P08LogDown + (1 : Rat))) = N3.frac (165768334451) (1265279962227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P08LogDown = ((q11EdgeS004G000082P08LogDown - (1 : Rat)) / (q11EdgeS004G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P08LogDown = N3.frac (165768334451) (1265279962227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt23 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165768334451 : Int) * 1265279962227 = (165768334451 : Int) * 1265279962227 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P08LogDown = q11EdgeS004G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P08LogH0 : Rat := ((150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244 : Rat) / 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995)
def q11EdgeS004G000082P08LogH1 : Rat := ((31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649 : Rat) / 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155)
def q11EdgeS004G000082P08LogH2 : Rat := ((11847048325803859127165560110904353463827535179617303371068852360469893664 : Rat) / 58508201355519988856973548827141899402579182568330210327861147126692091195)
def q11EdgeS004G000082P08LogH3 : Rat := ((1058315878593881065366969037189563431473604826085 : Rat) / 7309261207697404081967801924460014452090608365991)
def q11EdgeS004G000082P08LogH4 : Rat := ((220463944164255201926388 : Rat) / 1956696356771638223866091)
def q11EdgeS004G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P08LogP1 : Rat := ((27479140706658593471401 : Rat) / 1600933382813158546799529)
def q11EdgeS004G000082P08LogP2 : Rat := ((755103173976341343773795877258784019804902801 : Rat) / 2562987696205583249521177298187277794888914621841)
def q11EdgeS004G000082P08LogP3 : Rat := ((20749586365740387321260245837158132999185859416955933576469978294201 : Rat) / 4103172562594908309450093034630730607453605011285495269746106421871912889)
def q11EdgeS004G000082P08LogP4 : Rat := ((570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601 : Rat) / 6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281)
def q11EdgeS004G000082P08LogP5 : Rat := ((15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001 : Rat) / 10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649)
def q11EdgeS004G000082P08LogP6 : Rat := ((430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401 : Rat) / 16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321)
theorem q11EdgeS004G000082P08LogH6_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 6 0 = q11EdgeS004G000082P08LogH6 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P08LogH5_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 5 1 = q11EdgeS004G000082P08LogH5 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1600933382813158546799529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH6)) = q11EdgeS004G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 5 0 q11EdgeS004G000082P08LogH6 q11EdgeS004G000082P08LogH5 q11EdgeS004G000082P08LogH6_exact hBridge32
theorem q11EdgeS004G000082P08LogH4_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 4 2 = q11EdgeS004G000082P08LogH4 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH4 = N3.frac (220463944164255201926388) (1956696356771638223866091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17610267210944744014794819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (1 : Int) * (17610267210944744014794819 : Int) = (27479140706658593471401 : Int) * 1600933382813158546799529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH5) = N3.frac (27479140706658593471401) (17610267210944744014794819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17610267210944744014794819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1956696356771638223866091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17610267210944744014794819 + (27479140706658593471401 : Int) * 9) * (1956696356771638223866091 : Int) = (220463944164255201926388 : Int) * 9 * 17610267210944744014794819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH5)) = N3.frac (220463944164255201926388) (1956696356771638223866091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1956696356771638223866091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1956696356771638223866091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220463944164255201926388 : Int) * 1956696356771638223866091 = (220463944164255201926388 : Int) * 1956696356771638223866091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH5)) = q11EdgeS004G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 4 1 q11EdgeS004G000082P08LogH5 q11EdgeS004G000082P08LogH4 q11EdgeS004G000082P08LogH5_exact hBridge32
theorem q11EdgeS004G000082P08LogH3_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 3 3 = q11EdgeS004G000082P08LogH3 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH3 = N3.frac (1058315878593881065366969037189563431473604826085) (7309261207697404081967801924460014452090608365991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH4 = N3.frac (220463944164255201926388) (1956696356771638223866091) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1956696356771638223866091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1044180172528200583138257417780002064584372623713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (220463944164255201926388 : Int) * (1044180172528200583138257417780002064584372623713 : Int) = (2019386580811497461244517058508766698461743196 : Int) * 1600933382813158546799529 * 1956696356771638223866091 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH4) = N3.frac (2019386580811497461244517058508766698461743196) (1044180172528200583138257417780002064584372623713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1044180172528200583138257417780002064584372623713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7309261207697404081967801924460014452090608365991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1044180172528200583138257417780002064584372623713 + (2019386580811497461244517058508766698461743196 : Int) * 7) * (7309261207697404081967801924460014452090608365991 : Int) = (1058315878593881065366969037189563431473604826085 : Int) * 7 * 1044180172528200583138257417780002064584372623713 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH4)) = N3.frac (1058315878593881065366969037189563431473604826085) (7309261207697404081967801924460014452090608365991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7309261207697404081967801924460014452090608365991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7309261207697404081967801924460014452090608365991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1058315878593881065366969037189563431473604826085 : Int) * 7309261207697404081967801924460014452090608365991 = (1058315878593881065366969037189563431473604826085 : Int) * 7309261207697404081967801924460014452090608365991 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH4)) = q11EdgeS004G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 3 2 q11EdgeS004G000082P08LogH4 q11EdgeS004G000082P08LogH3 q11EdgeS004G000082P08LogH4_exact hBridge32
theorem q11EdgeS004G000082P08LogH2_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 2 4 = q11EdgeS004G000082P08LogH2 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH2 = N3.frac (11847048325803859127165560110904353463827535179617303371068852360469893664) (58508201355519988856973548827141899402579182568330210327861147126692091195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH3 = N3.frac (1058315878593881065366969037189563431473604826085) (7309261207697404081967801924460014452090608365991) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7309261207697404081967801924460014452090608365991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11701640271103997771394709765428379880515836513666042065572229425338418239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (1058315878593881065366969037189563431473604826085 : Int) * (11701640271103997771394709765428379880515836513666042065572229425338418239 : Int) = (29081610939972271154170069095194716662339733190252261099324587026295085 : Int) * 1600933382813158546799529 * 7309261207697404081967801924460014452090608365991 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH3) = N3.frac (29081610939972271154170069095194716662339733190252261099324587026295085) (11701640271103997771394709765428379880515836513666042065572229425338418239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11701640271103997771394709765428379880515836513666042065572229425338418239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58508201355519988856973548827141899402579182568330210327861147126692091195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11701640271103997771394709765428379880515836513666042065572229425338418239 + (29081610939972271154170069095194716662339733190252261099324587026295085 : Int) * 5) * (58508201355519988856973548827141899402579182568330210327861147126692091195 : Int) = (11847048325803859127165560110904353463827535179617303371068852360469893664 : Int) * 5 * 11701640271103997771394709765428379880515836513666042065572229425338418239 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH3)) = N3.frac (11847048325803859127165560110904353463827535179617303371068852360469893664) (58508201355519988856973548827141899402579182568330210327861147126692091195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58508201355519988856973548827141899402579182568330210327861147126692091195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58508201355519988856973548827141899402579182568330210327861147126692091195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11847048325803859127165560110904353463827535179617303371068852360469893664 : Int) * 58508201355519988856973548827141899402579182568330210327861147126692091195 = (11847048325803859127165560110904353463827535179617303371068852360469893664 : Int) * 58508201355519988856973548827141899402579182568330210327861147126692091195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH3)) = q11EdgeS004G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 2 3 q11EdgeS004G000082P08LogH3 q11EdgeS004G000082P08LogH2 q11EdgeS004G000082P08LogH3_exact hBridge32
theorem q11EdgeS004G000082P08LogH1_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 1 5 = q11EdgeS004G000082P08LogH1 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH1 = N3.frac (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649) (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH2 = N3.frac (11847048325803859127165560110904353463827535179617303371068852360469893664) (58508201355519988856973548827141899402579182568330210327861147126692091195) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58508201355519988856973548827141899402579182568330210327861147126692091195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (11847048325803859127165560110904353463827535179617303371068852360469893664 : Int) * (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) = (325546707903348364195931342071244037875568353219094557644202733513131215377780907039723095103264 : Int) * 1600933382813158546799529 * 58508201355519988856973548827141899402579182568330210327861147126692091195 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH2) = N3.frac (325546707903348364195931342071244037875568353219094557644202733513131215377780907039723095103264) (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 + (325546707903348364195931342071244037875568353219094557644202733513131215377780907039723095103264 : Int) * 3) * (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) = (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649 : Int) * 3 * 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH2)) = N3.frac (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649) (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649 : Int) * 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 = (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649 : Int) * 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH2)) = q11EdgeS004G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 1 4 q11EdgeS004G000082P08LogH2 q11EdgeS004G000082P08LogH1 q11EdgeS004G000082P08LogH2_exact hBridge32
theorem q11EdgeS004G000082P08LogH0_exact : hsum (q11EdgeS004G000082P08LogY ^ 2) 0 6 = q11EdgeS004G000082P08LogH0 := by
  have hBridge1 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt2 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge6 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge8 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P08LogH0 = N3.frac (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244) (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P08LogH1 = N3.frac (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649) (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155) := rfl
  have hInt19 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27479140706658593471401 : Int) * (31548124280705363070697879589680833537889164035221701940154451344742128032084875992667257578785649 : Int) * (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) = (866915346140655101434743180090294155921677926413925536322235941587817506344763460626883766434077064474451260828990724249 : Int) * 1600933382813158546799529 * 93667732718406044119505844742828768500040787046007822147530745833686990450121285256882603451047155 := rfl
  have hBridge23 : ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH1) = N3.frac (866915346140655101434743180090294155921677926413925536322235941587817506344763460626883766434077064474451260828990724249) (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 + (866915346140655101434743180090294155921677926413925536322235941587817506344763460626883766434077064474451260828990724249 : Int) * 1) * (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) = (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244 : Int) * 1 * 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH1)) = N3.frac (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244) (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244 : Int) * 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 = (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244 : Int) * 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P08LogY ^ 2) * q11EdgeS004G000082P08LogH1)) = q11EdgeS004G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 0 5 q11EdgeS004G000082P08LogH1 q11EdgeS004G000082P08LogH0 q11EdgeS004G000082P08LogH1_exact hBridge32
theorem q11EdgeS004G000082P08LogP0_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P08LogP0 := by
  have hBridge1 : q11EdgeS004G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P08LogP1_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P08LogP1 := by
  have hBridge1 : q11EdgeS004G000082P08LogP1 = N3.frac (27479140706658593471401) (1600933382813158546799529) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27479140706658593471401 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP0 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27479140706658593471401 : Int) * 1600933382813158546799529 = (27479140706658593471401 : Int) * 1600933382813158546799529 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP0 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 0 q11EdgeS004G000082P08LogP0 q11EdgeS004G000082P08LogP1 q11EdgeS004G000082P08LogP0_exact hBridge19
theorem q11EdgeS004G000082P08LogP2_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P08LogP2 := by
  have hBridge1 : q11EdgeS004G000082P08LogP2 = N3.frac (755103173976341343773795877258784019804902801) (2562987696205583249521177298187277794888914621841) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP1 = N3.frac (27479140706658593471401) (1600933382813158546799529) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2562987696205583249521177298187277794888914621841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27479140706658593471401 : Int) * (27479140706658593471401 : Int) * (2562987696205583249521177298187277794888914621841 : Int) = (755103173976341343773795877258784019804902801 : Int) * 1600933382813158546799529 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP1 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (755103173976341343773795877258784019804902801) (2562987696205583249521177298187277794888914621841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2562987696205583249521177298187277794888914621841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2562987696205583249521177298187277794888914621841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (755103173976341343773795877258784019804902801 : Int) * 2562987696205583249521177298187277794888914621841 = (755103173976341343773795877258784019804902801 : Int) * 2562987696205583249521177298187277794888914621841 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP1 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 1 q11EdgeS004G000082P08LogP1 q11EdgeS004G000082P08LogP2 q11EdgeS004G000082P08LogP1_exact hBridge19
theorem q11EdgeS004G000082P08LogP3_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P08LogP3 := by
  have hBridge1 : q11EdgeS004G000082P08LogP3 = N3.frac (20749586365740387321260245837158132999185859416955933576469978294201) (4103172562594908309450093034630730607453605011285495269746106421871912889) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP2 = N3.frac (755103173976341343773795877258784019804902801) (2562987696205583249521177298187277794888914621841) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (2562987696205583249521177298187277794888914621841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4103172562594908309450093034630730607453605011285495269746106421871912889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (755103173976341343773795877258784019804902801 : Int) * (27479140706658593471401 : Int) * (4103172562594908309450093034630730607453605011285495269746106421871912889 : Int) = (20749586365740387321260245837158132999185859416955933576469978294201 : Int) * 2562987696205583249521177298187277794888914621841 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP2 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (20749586365740387321260245837158132999185859416955933576469978294201) (4103172562594908309450093034630730607453605011285495269746106421871912889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4103172562594908309450093034630730607453605011285495269746106421871912889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4103172562594908309450093034630730607453605011285495269746106421871912889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20749586365740387321260245837158132999185859416955933576469978294201 : Int) * 4103172562594908309450093034630730607453605011285495269746106421871912889 = (20749586365740387321260245837158132999185859416955933576469978294201 : Int) * 4103172562594908309450093034630730607453605011285495269746106421871912889 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP2 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 2 q11EdgeS004G000082P08LogP2 q11EdgeS004G000082P08LogP3 q11EdgeS004G000082P08LogP2_exact hBridge19
theorem q11EdgeS004G000082P08LogP4_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P08LogP4 := by
  have hBridge1 : q11EdgeS004G000082P08LogP4 = N3.frac (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601) (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP3 = N3.frac (20749586365740387321260245837158132999185859416955933576469978294201) (4103172562594908309450093034630730607453605011285495269746106421871912889) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (4103172562594908309450093034630730607453605011285495269746106421871912889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20749586365740387321260245837158132999185859416955933576469978294201 : Int) * (27479140706658593471401 : Int) * (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 : Int) = (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601 : Int) * 4103172562594908309450093034630730607453605011285495269746106421871912889 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP3 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601) (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601 : Int) * 6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 = (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601 : Int) * 6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP3 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 3 q11EdgeS004G000082P08LogP3 q11EdgeS004G000082P08LogP4 q11EdgeS004G000082P08LogP3_exact hBridge19
theorem q11EdgeS004G000082P08LogP5_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P08LogP5 := by
  have hBridge1 : q11EdgeS004G000082P08LogP5 = N3.frac (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001) (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP4 = N3.frac (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601) (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570180803349144823182596541906874172572922648532581087609612918505487279142142957057645601 : Int) * (27479140706658593471401 : Int) * (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 : Int) = (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001 : Int) * 6568905930901203094095215085860718829872990260369379735021636720804022706891622602430728034229281 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP4 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001) (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001 : Int) * 10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 = (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001 : Int) * 10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP4 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 4 q11EdgeS004G000082P08LogP4 q11EdgeS004G000082P08LogP5 q11EdgeS004G000082P08LogP4_exact hBridge19
theorem q11EdgeS004G000082P08LogP6_exact : (q11EdgeS004G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P08LogP6 := by
  have hBridge1 : q11EdgeS004G000082P08LogP6 = N3.frac (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401) (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321) := rfl
  have hBridge2 : q11EdgeS004G000082P08LogP5 = N3.frac (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001) (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649) := rfl
  have hBridge3 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hInt4 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge8 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge10 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge9.trans hBridge8
  have hInt11 : (10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15668078523466783995609985321612535534191933938060690802692394202946931257736469071391229454363732395230586957001 : Int) * (27479140706658593471401 : Int) * (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 : Int) = (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401 : Int) * 10516380793339083378133146485097095270654269432583688458554100996747103035940121321411762338352553596492499923064728808649 * 1600933382813158546799529 := rfl
  have hBridge15 : (q11EdgeS004G000082P08LogP5 * (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401) (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401 : Int) * 16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 = (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401 : Int) * 16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 := rfl
  have hBridge19 : (q11EdgeS004G000082P08LogP5 * (q11EdgeS004G000082P08LogY ^ 2)) = q11EdgeS004G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08LogY ^ 2) 5 q11EdgeS004G000082P08LogP5 q11EdgeS004G000082P08LogP6 q11EdgeS004G000082P08LogP5_exact hBridge19
def q11EdgeS004G000082P08LogPositive : QI := ⟨((289766552035 : Rat) / 1099511627776), ((72441638013 : Rat) / 274877906944)⟩
theorem q11EdgeS004G000082P08LogPositive_exact : logPos q11EdgeS004G000082P08LogArgument q11EdgeS004G000082P08LogK = q11EdgeS004G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P08LogArgument q11EdgeS004G000082P08LogK q11EdgeS004G000082P08LogDown q11EdgeS004G000082P08LogUp q11EdgeS004G000082P08LogY q11EdgeS004G000082P08LogH0 q11EdgeS004G000082P08LogP6 q11EdgeS004G000082P08LogPositive
    q11EdgeS004G000082P08LogDown_exact q11EdgeS004G000082P08LogUp_exact q11EdgeS004G000082P08LogY_exact q11EdgeS004G000082P08LogH0_exact q11EdgeS004G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08LogDown = N3.frac (715524148339) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P08LogUp = N3.frac (1431048296679) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P08LogY = N3.frac (165768334451) (1265279962227) := rfl
  have hBridge7 : q11EdgeS004G000082P08LogH0 = N3.frac (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244) (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995) := rfl
  have hBridge8 : q11EdgeS004G000082P08LogP6 = N3.frac (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401) (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (715524148339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715524148338 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1265279962227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265279962226 rfl
  have hInt15 : (0 : Int) * 1265279962227 ≤ (165768334451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165768334451 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G000082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165768334451 : Int) * (150822715547457214382222202319437763755991816131773927630519602006315027463268715636313124517016785755200839052677901514244 : Int) * (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) = (25001630353678925076325017382686347160582777331750797523377843340294240086598378571285567305497646381849145300760132385390038732420044 : Int) * 1265279962227 * 149955800201316559280787459139347469600070138205360002094197366064727209956923952175686240750582708690726387791848910789995 := rfl
  have hBridge21 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0) = N3.frac (25001630353678925076325017382686347160582777331750797523377843340294240086598378571285567305497646381849145300760132385390038732420044) (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25001630353678925076325017382686347160582777331750797523377843340294240086598378571285567305497646381849145300760132385390038732420044 : Int) * (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) = (50003260707357850152650034765372694321165554663501595046755686680588480173196757142571134610995292763698290601520264770780077464840088 : Int) * 1 * 189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) = N3.frac (50003260707357850152650034765372694321165554663501595046755686680588480173196757142571134610995292763698290601520264770780077464840088) (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21302285175290844016368840232604053598554955096443288994349445621333295155986697202674305334664078618409945413268493321156036405182184723888511340919461876867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165768334451 : Int) * (430545334349319374557629116663971736134944481902767343036425438812362740937548732641589529554156628894806431932288763582572081710228401 : Int) * (21302285175290844016368840232604053598554955096443288994349445621333295155986697202674305334664078618409945413268493321156036405182184723888511340919461876867 : Int) = (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 1265279962227 * 16836025078431666748836769992741026914486726050637323047130318254130948540461412826823511034923938527908348687998346858337753133831352624004326321 := rfl
  have hBridge31 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) = N3.frac (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851) (21302285175290844016368840232604053598554955096443288994349445621333295155986697202674305334664078618409945413268493321156036405182184723888511340919461876867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1265279962227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (165768334451 : Int) * (165768334451 : Int) * (1600933382813158546799529 : Int) = (27479140706658593471401 : Int) * 1265279962227 * 1265279962227 := rfl
  have hBridge36 : (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) = N3.frac (27479140706658593471401) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G000082P08LogY ^ 2) = (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogY) := pow_two q11EdgeS004G000082P08LogY
  have hBridge38 : (q11EdgeS004G000082P08LogY ^ 2) = N3.frac (27479140706658593471401) (1600933382813158546799529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1600933382813158546799529 - (27479140706658593471401 : Int) * 1) * (1600933382813158546799529 : Int) = (1573454242106499953328128 : Int) * 1 * 1600933382813158546799529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2)) = N3.frac (1573454242106499953328128) (1600933382813158546799529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (21302285175290844016368840232604053598554955096443288994349445621333295155986697202674305334664078618409945413268493321156036405182184723888511340919461876867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1600933382813158546799529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20936643170452032052712708726267884957648244051954527337366730896113603596927662224901436039051947600332076045108033186306267803417883126385013304368608313344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1573454242106499953328128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 1600933382813158546799529 * (20936643170452032052712708726267884957648244051954527337366730896113603596927662224901436039051947600332076045108033186306267803417883126385013304368608313344 : Int) = (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 21302285175290844016368840232604053598554955096443288994349445621333295155986697202674305334664078618409945413268493321156036405182184723888511340919461876867 * (1573454242106499953328128 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))) = N3.frac (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851) (20936643170452032052712708726267884957648244051954527337366730896113603596927662224901436039051947600332076045108033186306267803417883126385013304368608313344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (20936643170452032052712708726267884957648244051954527337366730896113603596927662224901436039051947600332076045108033186306267803417883126385013304368608313344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * (10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 : Int) = (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 1 * 20936643170452032052712708726267884957648244051954527337366730896113603596927662224901436039051947600332076045108033186306267803417883126385013304368608313344 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2)))) = N3.frac (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851) (10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G000082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G000082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G000082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1431048296679 : Int) * 549755813888 - (715524148339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1431048296678 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (715524148339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1431048296678 : Int) = (1 : Int) * 1099511627776 * (715524148339 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) / q11EdgeS004G000082P08LogDown) = N3.frac (1) (1431048296678) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((50003260707357850152650034765372694321165554663501595046755686680588480173196757142571134610995292763698290601520264770780077464840088 : Int) * 10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 - (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865) * (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) = (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577 : Int) * 189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 * 10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) = N3.frac (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577) (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G000082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577 : Int) * 1 + (0 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) * (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) = (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogK : Rat) * L2.lo)) = N3.frac (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577) (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((50003260707357850152650034765372694321165554663501595046755686680588480173196757142571134610995292763698290601520264770780077464840088 : Int) * 10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 + (71370782980735592545883203584768964137628598944374853782902818016572183073266647616642193847393184975872963105457609947465077795756441644566942851 : Int) * 189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865) * (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) = (13794167223324618988861048460338661971711683428761050688993900272489642765112391409434574109313884608246136501068775339926087110479909674609590936393423251087 : Int) * 189736069214441375122464362586648872265004775265028573018682684230260935851355836505963841164700917780441628570462743782855966329518865 * 10468321585226016026356354363133942478824122025977263668683365448056801798463831112450718019525973800166038022554016593153133901708941563192506652184304156672 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) = N3.frac (13794167223324618988861048460338661971711683428761050688993900272489642765112391409434574109313884608246136501068775339926087110479909674609590936393423251087) (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1431048296678 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13794167223324618988861048460338661971711683428761050688993900272489642765112391409434574109313884608246136501068775339926087110479909674609590936393423251087 : Int) * 1431048296678 + (1 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) * (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) = (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 * 1431048296678 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) / q11EdgeS004G000082P08LogDown)) = N3.frac (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207) (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G000082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207 : Int) * 1 + (0 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) * (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Int) = (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) / q11EdgeS004G000082P08LogDown)) + ((q11EdgeS004G000082P08LogK : Rat) * L2.hi)) = N3.frac (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207) (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (289766552035 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 ≤ (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24727580504985878719387324507439286848121915932863838508120641360022789071540005907939968286136745771172084531473878478766705076196837835641255813744166961152 rfl
  have hInt114 : (13794167222610911159053692534879829935863993787384764699550151734660614584946669578701907633147462669772204651310045708871511011005258896652026519947753822577 : Int) * 1099511627776 < ((289766552035 : Int)+1) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27614027421144201412394447308230425545998694197022479835296185880261219920779149654313621811493123229658105581296204486998964432347869980321277447177353822207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogK : Rat) * L2.lo))) = N3.frac (289766552035) 1099511627776 := root129_rdn_cert (289766552035 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((289766552052 : Int)-1) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 < (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12207330165056602459927988697927388780391067480801268614496348779384672078915318332964651538922692404017690473489636234828491881069975638245956607453033398271 rfl
  have hInt118 : (13794167223361194699162115579982301353605250360809780252067184330667739527120998283419827570668938514336601054245179962862144712700148519157450117249828120207 : Int) * 1099511627776 ≤ (289766552052 : Int) * 52341607926130080131781771815669712394120610129886318343416827240284008992319155562253590097629869000830190112770082965765669508544707815962533260921520783360 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40134277761073477671853783117742323613729542649085049728920478460899336913403837229288938558707176596812499639280446730937177627474732177716576653468487385088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) / q11EdgeS004G000082P08LogDown)) + ((q11EdgeS004G000082P08LogK : Rat) * L2.hi))) = N3.frac (289766552052) 1099511627776 := root129_rup_cert (289766552052 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G000082P08LogPositive.lo = N3.frac (289766552035) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G000082P08LogPositive.hi = N3.frac (72441638013) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (289766552035 : Int) * 1099511627776 = (289766552035 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogK : Rat) * L2.lo))) = q11EdgeS004G000082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (289766552052 : Int) * 274877906944 = (72441638013 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082P08LogY * q11EdgeS004G000082P08LogP6) / ((1 : Rat) - (q11EdgeS004G000082P08LogY ^ 2))))) + ((q11EdgeS004G000082P08LogUp - q11EdgeS004G000082P08LogDown) / q11EdgeS004G000082P08LogDown)) + ((q11EdgeS004G000082P08LogK : Rat) * L2.hi))) = q11EdgeS004G000082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G000082P08LogValue : QI := ⟨((289766552035 : Rat) / 1099511627776), ((72441638013 : Rat) / 274877906944)⟩
theorem q11EdgeS004G000082P08LogValue_exact : logI q11EdgeS004G000082P08LogArgument = q11EdgeS004G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P08LogArgument q11EdgeS004G000082P08LogK q11EdgeS004G000082P08LogPositive q11EdgeS004G000082P08LogValue q11EdgeS004G000082P08LogK_exact q11EdgeS004G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08LogArgument = N3.frac (58981421507695687054560984568454897882561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (58981421507695687054560984568454897882561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58981421507695687054560984568454897882560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P08LogPositive.lo = N3.frac (289766552035) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082P08LogPositive.hi = N3.frac (72441638013) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G000082P08LogValue.lo = N3.frac (289766552035) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082P08LogValue.hi = N3.frac (72441638013) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (289766552035 : Int) * 1099511627776 = (289766552035 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082P08LogPositive.lo = q11EdgeS004G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72441638013 : Int) * 274877906944 = (72441638013 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G000082P08LogPositive.hi = q11EdgeS004G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P08AtanMagnitude : Rat := ((213248496175318316831 : Rat) / 116217470230000000000)
def q11EdgeS004G000082P08AtanReduced : Rat := ((116217470230000000000 : Rat) / 213248496175318316831)
def q11EdgeS004G000082P08AtanRatio : Rat := ((19186444284681683169 : Rat) / 542714462580636633662)
def q11EdgeS004G000082P08AtanDown : Rat := ((38870750719 : Rat) / 1099511627776)
def q11EdgeS004G000082P08AtanUp : Rat := ((75919435 : Rat) / 2147483648)
def q11EdgeS004G000082P08AtanIndex : Nat := 2
theorem q11EdgeS004G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P08AtanArgument = q11EdgeS004G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P08AtanArgument = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (213248496175318316831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213248496175318316831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P08AtanMagnitude = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (213248496175318316831 : Int) * 116217470230000000000 = (213248496175318316831 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P08AtanArgument = q11EdgeS004G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P08AtanMagnitude = q11EdgeS004G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P08AtanMagnitude = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (213248496175318316831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97031025945318316830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (213248496175318316831 : Int) = (116217470230000000000 : Int) * 1 * (213248496175318316831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P08AtanMagnitude) = N3.frac (116217470230000000000) (213248496175318316831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P08AtanReduced = N3.frac (116217470230000000000) (213248496175318316831) := rfl
  have hInt14 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 213248496175318316831 = (116217470230000000000 : Int) * 213248496175318316831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P08AtanMagnitude) = q11EdgeS004G000082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P08AtanIndex_exact : atIdx q11EdgeS004G000082P08AtanReduced = q11EdgeS004G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P08AtanReduced = N3.frac (116217470230000000000) (213248496175318316831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (213248496175318316831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213248496175318316830 rfl
  have hInt12 : (1 : Int) * 213248496175318316831 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716491265664681683169 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (213248496175318316831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213248496175318316830 rfl
  have hInt24 : (3 : Int) * 213248496175318316831 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 289994273314045049507 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (213248496175318316831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213248496175318316830 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (116217470230000000000 : Int) * 8 < (5 : Int) * 213248496175318316831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136502719036591584154 rfl
  have hBridge37 : q11EdgeS004G000082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G000082P08AtanIndex]
theorem q11EdgeS004G000082P08AtanRatio_exact : (q11EdgeS004G000082P08AtanReduced - (q11EdgeS004G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P08AtanReduced * ((q11EdgeS004G000082P08AtanIndex : Rat) / 4)) = q11EdgeS004G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P08AtanReduced = N3.frac (116217470230000000000) (213248496175318316831) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G000082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G000082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426496992350636633662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 2 - (1 : Int) * 213248496175318316831) * (426496992350636633662 : Int) = (19186444284681683169 : Int) * 213248496175318316831 * 2 := rfl
  have hBridge16 : (q11EdgeS004G000082P08AtanReduced - ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (19186444284681683169) (426496992350636633662) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (213248496175318316831 : Int) = (58108735115000000000 : Int) * 213248496175318316831 * 2 := rfl
  have hBridge22 : (q11EdgeS004G000082P08AtanReduced * ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (58108735115000000000) (213248496175318316831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 213248496175318316831 + (58108735115000000000 : Int) * 1) * (213248496175318316831 : Int) = (271357231290318316831 : Int) * 1 * 213248496175318316831 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P08AtanReduced * ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (271357231290318316831) (213248496175318316831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (426496992350636633662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (213248496175318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (542714462580636633662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271357231290318316831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19186444284681683169 : Int) * 213248496175318316831 * (542714462580636633662 : Int) = (19186444284681683169 : Int) * 426496992350636633662 * (271357231290318316831 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P08AtanReduced - ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P08AtanReduced * ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19186444284681683169) (542714462580636633662) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P08AtanRatio = N3.frac (19186444284681683169) (542714462580636633662) := rfl
  have hInt35 : (542714462580636633662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (542714462580636633662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19186444284681683169 : Int) * 542714462580636633662 = (19186444284681683169 : Int) * 542714462580636633662 := rfl
  have hBridge38 : ((q11EdgeS004G000082P08AtanReduced - ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P08AtanReduced * ((q11EdgeS004G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P08AtanDown_exact : rdn q11EdgeS004G000082P08AtanRatio = q11EdgeS004G000082P08AtanDown := by
  have hBridge1 : q11EdgeS004G000082P08AtanRatio = N3.frac (19186444284681683169) (542714462580636633662) := rfl
  have hInt2 : 0 < (542714462580636633662 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (38870750719 : Int) * 542714462580636633662 ≤ (19186444284681683169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115909379763765999166 rfl
  have hInt4 : (19186444284681683169 : Int) * 1099511627776 < ((38870750719 : Int)+1) * 542714462580636633662 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426805082816870634495 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P08AtanRatio) = N3.frac (38870750719) 1099511627776 := root129_rdn_cert (38870750719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38870750719 : Int) * 1099511627776 = (38870750719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P08AtanRatio) = q11EdgeS004G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P08AtanUp_exact : rup q11EdgeS004G000082P08AtanRatio = q11EdgeS004G000082P08AtanUp := by
  have hBridge1 : q11EdgeS004G000082P08AtanRatio = N3.frac (19186444284681683169) (542714462580636633662) := rfl
  have hInt2 : 0 < (542714462580636633662 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((38870750720 : Int)-1) * 542714462580636633662 < (19186444284681683169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115909379763765999165 rfl
  have hInt4 : (19186444284681683169 : Int) * 1099511627776 ≤ (38870750720 : Int) * 542714462580636633662 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426805082816870634496 rfl
  have hBridge5 : (rup q11EdgeS004G000082P08AtanRatio) = N3.frac (38870750720) 1099511627776 := root129_rup_cert (38870750720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P08AtanUp = N3.frac (75919435) (2147483648) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38870750720 : Int) * 2147483648 = (75919435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P08AtanRatio) = q11EdgeS004G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P08AtanH0 : Rat := ((8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082P08AtanH1 : Rat := ((2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082P08AtanH2 : Rat := ((1223333001354061153537889831652687418814131139614330640711049328128054749893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082P08AtanH3 : Rat := ((144548157054057889256096938998248467764868929574975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082P08AtanH4 : Rat := ((13284585598407793170615287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P08AtanP1 : Rat := ((1510935261458639016961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082P08AtanP2 : Rat := ((2282925364319085846803853671520952445675521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082P08AtanP3 : Rat := ((3449352432228016706108624980893606242168191874845030707021511681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082P08AtanP4 : Rat := ((5211748219051430842025687536949945965662077170555288632568314712030488658654018621441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082P08AtanP5 : Rat := ((7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082P08AtanP6 : Rat := ((11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082P08AtanH6_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 6 0 = q11EdgeS004G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P08AtanH5_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 5 1 = q11EdgeS004G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1510935261458639016961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH6)) = q11EdgeS004G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 5 0 q11EdgeS004G000082P08AtanH6 q11EdgeS004G000082P08AtanH5 q11EdgeS004G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eaf81cbc75974a64 : q11EdgeS004G000082P08AtanH4 = N3.frac (13284585598407793170615287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanH4_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 4 2 = q11EdgeS004G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH4 = N3.frac (13284585598407793170615287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaf81cbc75974a64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1510935261458639016961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1510935261458639016961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH5) = N3.frac (-1510935261458639016961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1510935261458639016961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284585598407793170615287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH5)) = N3.frac (13284585598407793170615287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284585598407793170615287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284585598407793170615287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH5)) = q11EdgeS004G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 4 1 q11EdgeS004G000082P08AtanH5 q11EdgeS004G000082P08AtanH4 q11EdgeS004G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5964d2053a592bee : q11EdgeS004G000082P08AtanH3 = N3.frac (144548157054057889256096938998248467764868929574975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanH3_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 3 3 = q11EdgeS004G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH3 = N3.frac (144548157054057889256096938998248467764868929574975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5964d2053a592bee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH4 = N3.frac (13284585598407793170615287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaf81cbc75974a64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1510935261458639016961 : Int) * (13284585598407793170615287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20072148814499949438265634380507311581198882807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH4) = N3.frac (-20072148814499949438265634380507311581198882807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20072148814499949438265634380507311581198882807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144548157054057889256096938998248467764868929574975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH4)) = N3.frac (144548157054057889256096938998248467764868929574975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144548157054057889256096938998248467764868929574975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144548157054057889256096938998248467764868929574975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH4)) = q11EdgeS004G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 3 2 q11EdgeS004G000082P08AtanH4 q11EdgeS004G000082P08AtanH3 q11EdgeS004G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3c2029ed327f8519 : q11EdgeS004G000082P08AtanH2 = N3.frac (1223333001354061153537889831652687418814131139614330640711049328128054749893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanH2_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 2 4 = q11EdgeS004G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH2 = N3.frac (1223333001354061153537889831652687418814131139614330640711049328128054749893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c2029ed327f8519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH3 = N3.frac (144548157054057889256096938998248467764868929574975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5964d2053a592bee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1510935261458639016961 : Int) * (144548157054057889256096938998248467764868929574975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-218402907471837372667067272431022530863040184094659453444753873546150975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH3) = N3.frac (-218402907471837372667067272431022530863040184094659453444753873546150975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-218402907471837372667067272431022530863040184094659453444753873546150975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223333001354061153537889831652687418814131139614330640711049328128054749893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH3)) = N3.frac (1223333001354061153537889831652687418814131139614330640711049328128054749893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223333001354061153537889831652687418814131139614330640711049328128054749893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223333001354061153537889831652687418814131139614330640711049328128054749893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH3)) = q11EdgeS004G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 2 3 q11EdgeS004G000082P08AtanH3 q11EdgeS004G000082P08AtanH2 q11EdgeS004G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5f95246efa93432 : q11EdgeS004G000082P08AtanH1 = N3.frac (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanH1_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 1 5 = q11EdgeS004G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH1 = N3.frac (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5f95246efa93432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH2 = N3.frac (1223333001354061153537889831652687418814131139614330640711049328128054749893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3c2029ed327f8519
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1510935261458639016961 : Int) * (1223333001354061153537889831652687418814131139614330640711049328128054749893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1848376968251879987587708935541094806152851883660131708211101791902773994855300233889112239935173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH2) = N3.frac (-1848376968251879987587708935541094806152851883660131708211101791902773994855300233889112239935173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1848376968251879987587708935541094806152851883660131708211101791902773994855300233889112239935173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH2)) = N3.frac (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH2)) = q11EdgeS004G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 1 4 q11EdgeS004G000082P08AtanH2 q11EdgeS004G000082P08AtanH1 q11EdgeS004G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_833742a95e87be26 : q11EdgeS004G000082P08AtanH0 = N3.frac (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanH0_exact : hsum (-q11EdgeS004G000082P08AtanDown ^ 2) 0 6 = q11EdgeS004G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge8 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (-1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P08AtanH0 = N3.frac (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_833742a95e87be26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P08AtanH1 = N3.frac (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5f95246efa93432
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1510935261458639016961 : Int) * (2465216649520399265178662361690291597559970871438273817580621955242761009281784535042632098171810107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3724782762895294529288856418189165599723947516431328962675887838372972516835310188408860831173966768593986759756444224827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH1) = N3.frac (-3724782762895294529288856418189165599723947516431328962675887838372972516835310188408860831173966768593986759756444224827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3724782762895294529288856418189165599723947516431328962675887838372972516835310188408860831173966768593986759756444224827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH1)) = N3.frac (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P08AtanDown ^ 2)) * q11EdgeS004G000082P08AtanH1)) = q11EdgeS004G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P08AtanDown ^ 2) 0 5 q11EdgeS004G000082P08AtanH1 q11EdgeS004G000082P08AtanH0 q11EdgeS004G000082P08AtanH1_exact hBridge33
theorem q11EdgeS004G000082P08AtanP0_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4642876d77af688f : q11EdgeS004G000082P08AtanP1 = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP1_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP1 = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4642876d77af688f
  have hBridge2 : q11EdgeS004G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP0 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1510935261458639016961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1510935261458639016961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP0 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 0 q11EdgeS004G000082P08AtanP0 q11EdgeS004G000082P08AtanP1 q11EdgeS004G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_028bda3fdc5238b3 : q11EdgeS004G000082P08AtanP2 = N3.frac (2282925364319085846803853671520952445675521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP2_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP2 = N3.frac (2282925364319085846803853671520952445675521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_028bda3fdc5238b3
  have hBridge2 : q11EdgeS004G000082P08AtanP1 = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4642876d77af688f
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1510935261458639016961 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2282925364319085846803853671520952445675521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP1 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (2282925364319085846803853671520952445675521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2282925364319085846803853671520952445675521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2282925364319085846803853671520952445675521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP1 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 1 q11EdgeS004G000082P08AtanP1 q11EdgeS004G000082P08AtanP2 q11EdgeS004G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7bc06eb1660e030 : q11EdgeS004G000082P08AtanP3 = N3.frac (3449352432228016706108624980893606242168191874845030707021511681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP3_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP3 = N3.frac (3449352432228016706108624980893606242168191874845030707021511681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7bc06eb1660e030
  have hBridge2 : q11EdgeS004G000082P08AtanP2 = N3.frac (2282925364319085846803853671520952445675521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_028bda3fdc5238b3
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2282925364319085846803853671520952445675521 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3449352432228016706108624980893606242168191874845030707021511681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP2 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (3449352432228016706108624980893606242168191874845030707021511681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3449352432228016706108624980893606242168191874845030707021511681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3449352432228016706108624980893606242168191874845030707021511681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP2 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 2 q11EdgeS004G000082P08AtanP2 q11EdgeS004G000082P08AtanP3 q11EdgeS004G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da00495c0feafd56 : q11EdgeS004G000082P08AtanP4 = N3.frac (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP4_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP4 = N3.frac (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da00495c0feafd56
  have hBridge2 : q11EdgeS004G000082P08AtanP3 = N3.frac (3449352432228016706108624980893606242168191874845030707021511681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7bc06eb1660e030
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3449352432228016706108624980893606242168191874845030707021511681 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP3 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP3 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 3 q11EdgeS004G000082P08AtanP3 q11EdgeS004G000082P08AtanP4 q11EdgeS004G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0063b2366e3aced1 : q11EdgeS004G000082P08AtanP5 = N3.frac (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP5_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP5 = N3.frac (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0063b2366e3aced1
  have hBridge2 : q11EdgeS004G000082P08AtanP4 = N3.frac (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da00495c0feafd56
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5211748219051430842025687536949945965662077170555288632568314712030488658654018621441 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP4 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP4 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 4 q11EdgeS004G000082P08AtanP4 q11EdgeS004G000082P08AtanP5 q11EdgeS004G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88604553f7839545 : q11EdgeS004G000082P08AtanP6 = N3.frac (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanP6_exact : (q11EdgeS004G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P08AtanP6 = N3.frac (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88604553f7839545
  have hBridge2 : q11EdgeS004G000082P08AtanP5 = N3.frac (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0063b2366e3aced1
  have hBridge3 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38870750719 : Int) * (38870750719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1510935261458639016961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P08AtanDown ^ 2) = (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanDown) := pow_two q11EdgeS004G000082P08AtanDown
  have hBridge10 : (q11EdgeS004G000082P08AtanDown ^ 2) = N3.frac (1510935261458639016961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7874614158009069911553522700633051569420400189448419480000737602692676009623086653151356117050888637260801 : Int) * (1510935261458639016961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P08AtanP5 * (q11EdgeS004G000082P08AtanDown ^ 2)) = N3.frac (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P08AtanP5 * (q11EdgeS004G000082P08AtanDown ^ 2)) = q11EdgeS004G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P08AtanDown ^ 2) 5 q11EdgeS004G000082P08AtanP5 q11EdgeS004G000082P08AtanP6 q11EdgeS004G000082P08AtanP5_exact hBridge19
def q11EdgeS004G000082P08AtanSeries : QI := ⟨((5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001 : Rat) / (45045 * 2 ^ 520)), ((5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082P08AtanShifted : QI := ⟨((7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G000082P08AtanPositive : QI := ⟨((3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082P08AtanValue : QI := ⟨((1178468319805 : Rat) / 1099511627776), ((1178468319807 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b59906e6046f874a : q11EdgeS004G000082P08AtanSeries.lo = N3.frac (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f4cede409387f43 : q11EdgeS004G000082P08AtanSeries.hi = N3.frac (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanSeries_exact : atser q11EdgeS004G000082P08AtanRatio = q11EdgeS004G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P08AtanRatio q11EdgeS004G000082P08AtanDown q11EdgeS004G000082P08AtanUp q11EdgeS004G000082P08AtanH0 q11EdgeS004G000082P08AtanP6 q11EdgeS004G000082P08AtanSeries
    q11EdgeS004G000082P08AtanDown_exact q11EdgeS004G000082P08AtanUp_exact q11EdgeS004G000082P08AtanH0_exact q11EdgeS004G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08AtanDown = N3.frac (38870750719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082P08AtanUp = N3.frac (75919435) (2147483648) := rfl
  have hBridge6 : q11EdgeS004G000082P08AtanH0 = N3.frac (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_833742a95e87be26
  have hBridge7 : q11EdgeS004G000082P08AtanP6 = N3.frac (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88604553f7839545
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38870750719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38870750719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38870750719 : Int) * (8943771044808242968628471074572246978952706624636828142995558782574971037771519429203312288284503619156810504125813620323013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (347651094770551391589941836465799871874571498896598050653224051361582820137861465010427120727016404330897694076995222248630750581996347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) = N3.frac (347651094770551391589941836465799871874571498896598050653224051361582820137861465010427120727016404330897694076995222248630750581996347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38870750719 : Int) * (11898032201717334583556821286307255506023612643153287724480240025039673823042173655552861365952088515689836299008839686419445761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) = N3.frac (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat)) = N3.frac (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((347651094770551391589941836465799871874571498896598050653224051361582820137861465010427120727016404330897694076995222248630750581996347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) - ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat))) = N3.frac (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((347651094770551391589941836465799871874571498896598050653224051361582820137861465010427120727016404330897694076995222248630750581996347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (462485443759589236298554876592082256815684049979828149243554163854603479260542050388904244283089466790802347100690154228244405849972252159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5463697000910355528714287522076282149634964507400124380754645922997967718622462249194855995152161917708727358368388391478014092037712716338847913628203848138871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) + ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat))) = N3.frac (5463697000910355528714287522076282149634964507400124380754645922997967718622462249194855995152161917708727358368388391478014092037712716338847913628203848138871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75919435 : Int) * 1099511627776 - (38870750719 : Int) * 2147483648) * (1099511627776 : Int) = (1 : Int) * 2147483648 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082P08AtanUp - q11EdgeS004G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5463697000910355528714287522076282149634964507400124380754645922997967718622462249194855995152161917708727358368388391478014092037712716338847913628203848138871 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) + ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P08AtanUp - q11EdgeS004G000082P08AtanDown)) = N3.frac (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082P08AtanSeries.lo = N3.frac (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59906e6046f874a
  have hBridge52 : q11EdgeS004G000082P08AtanSeries.hi = N3.frac (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f4cede409387f43
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) - ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat))) = q11EdgeS004G000082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanH0) + ((q11EdgeS004G000082P08AtanDown * q11EdgeS004G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P08AtanUp - q11EdgeS004G000082P08AtanDown)) = q11EdgeS004G000082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a16c3747246b2f21 : q11EdgeS004G000082P08AtanShifted.lo = N3.frac (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82866eef76e7c20d : q11EdgeS004G000082P08AtanShifted.hi = N3.frac (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanShifted_exact : atanS q11EdgeS004G000082P08AtanReduced = q11EdgeS004G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P08AtanReduced q11EdgeS004G000082P08AtanRatio q11EdgeS004G000082P08AtanIndex q11EdgeS004G000082P08AtanSeries q11EdgeS004G000082P08AtanShifted
    q11EdgeS004G000082P08AtanIndex_exact q11EdgeS004G000082P08AtanRatio_exact q11EdgeS004G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P08AtanSeries.lo = N3.frac (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b59906e6046f874a
  have hBridge9 : q11EdgeS004G000082P08AtanSeries.hi = N3.frac (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f4cede409387f43
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5463697000910355525509263396822328742085979212616994341021955456637758644364631893682453883876605508513620945486578386617753826629929947537114181087896140677001 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G000082P08AtanSeries.lo) = N3.frac (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5463697001050974692163271392138866196850997683642569984090989548488418443868787119169992337510481106121222354209282795590377853366038170403321454439825689116791 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G000082P08AtanSeries.hi) = N3.frac (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P08AtanShifted.lo = N3.frac (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16c3747246b2f21
  have hBridge21 : q11EdgeS004G000082P08AtanShifted.hi = N3.frac (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82866eef76e7c20d
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G000082P08AtanSeries.lo) = q11EdgeS004G000082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G000082P08AtanSeries.hi) = q11EdgeS004G000082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c1c60de5abb3e6a9 : q11EdgeS004G000082P08AtanPositive.lo = N3.frac (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d81b79261aef032 : q11EdgeS004G000082P08AtanPositive.hi = N3.frac (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P08AtanPositive_exact : atanP q11EdgeS004G000082P08AtanMagnitude = q11EdgeS004G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P08AtanMagnitude q11EdgeS004G000082P08AtanReduced q11EdgeS004G000082P08AtanShifted q11EdgeS004G000082P08AtanPositive
    q11EdgeS004G000082P08AtanReduced_exact q11EdgeS004G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08AtanMagnitude = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (213248496175318316831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97031025945318316830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P08AtanShifted.lo = N3.frac (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16c3747246b2f21
  have hBridge24 : q11EdgeS004G000082P08AtanShifted.hi = N3.frac (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82866eef76e7c20d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1471507435615439685278736839223208376317770077117047463950882183585429427914037642465922019181352536008741686969649092787448294505114313302778976142980151768312569798441501531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P08AtanShifted.hi) = N3.frac (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7357537178063787937615701446118251629659500645387780356996824920498430728400445434624699355056128171334608497578128465342280288700133748893488886936037503669781433190950694713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P08AtanShifted.lo) = N3.frac (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P08AtanPositive.lo = N3.frac (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c60de5abb3e6a9
  have hBridge46 : q11EdgeS004G000082P08AtanPositive.hi = N3.frac (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d81b79261aef032
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P08AtanShifted.hi) = q11EdgeS004G000082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P08AtanShifted.lo) = q11EdgeS004G000082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P08AtanValue_exact : atanI q11EdgeS004G000082P08AtanArgument = q11EdgeS004G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P08AtanArgument q11EdgeS004G000082P08AtanMagnitude q11EdgeS004G000082P08AtanPositive q11EdgeS004G000082P08AtanValue
    q11EdgeS004G000082P08AtanMagnitude_exact q11EdgeS004G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08AtanArgument = N3.frac (213248496175318316831) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (213248496175318316831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213248496175318316831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P08AtanPositive.lo = N3.frac (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1c60de5abb3e6a9
  have hBridge10 : q11EdgeS004G000082P08AtanPositive.hi = N3.frac (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d81b79261aef032
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1178468319805 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2484830044247140939275501879866469719111484504449909098529116958967997592779480063731500334250012745807282154959340039579082692675074457434810523915541492154081172486331826176 rfl
  have hInt13 : (3160767160076659700715856886349871315068116485669337847626674281749094002922902688055799170358624934288593678229921526094597548586832105778641778252742837060384414147987700901 : Int) * 1099511627776 < ((1178468319805 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 464167554406493271419380718005514357120488314830287970316380234549809344401491242762837691926394309369951658771178828393121133747113693166933146589727346245918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P08AtanPositive.lo) = N3.frac (1178468319805) 1099511627776 := root129_rdn_cert (1178468319805 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1178468319807 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12424150654580556912701629137317168439592184336261152551134564493989156938858763376191927540957024027095978097384656965272271307276007165738097635687353684605000089241839992831 rfl
  have hInt17 : (15803835800396708992430992121713487682537304233490945802796756726656191352505393647821851766073283462814426779074134805447379772102861318212919980703132144238747078303827038407 : Int) * 1099511627776 ≤ (1178468319807 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2320837338687614140772783852042751941567679760139832793092921473599877747046093156279762589925011248790190971267937374588747824834933587270620716838990507394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G000082P08AtanPositive.hi) = N3.frac (1178468319807) 1099511627776 := root129_rup_cert (1178468319807 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P08AtanValue.lo = N3.frac (1178468319805) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082P08AtanValue.hi = N3.frac (1178468319807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1178468319805 : Int) * 1099511627776 = (1178468319805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P08AtanPositive.lo) = q11EdgeS004G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1178468319807 : Int) * 1099511627776 = (1178468319807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P08AtanPositive.hi) = q11EdgeS004G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P08 : EV := ⟨⟨((-312923431649 : Rat) / 1099511627776), ((-312923431639 : Rat) / 1099511627776)⟩, ⟨((289766552035 : Rat) / 2199023255552), ((72441638013 : Rat) / 549755813888)⟩, ⟨((1178468319805 : Rat) / 1099511627776), ((1178468319807 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082P08AtU_exact : edge q11EdgeS004G000082P08U q11EdgeS004G000082Y = q11EdgeS004G000082P08 := by
  refine q11Edge082_exact q11EdgeS004G000082P08U q11EdgeS004G000082Y q11EdgeS004G000082P08LogArgument q11EdgeS004G000082P08AtanArgument q11EdgeS004G000082P08LogValue q11EdgeS004G000082P08AtanValue q11EdgeS004G000082P08
    q11EdgeS004G000082P08LogArgument_exact q11EdgeS004G000082P08AtanArgument_exact q11EdgeS004G000082P08LogValue_exact q11EdgeS004G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P08U = N3.frac (213248496175318316831) (212877805902500845000) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (213248496175318316831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213248496175318316831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P08LogValue.lo = N3.frac (289766552035) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082P08LogValue.hi = N3.frac (72441638013) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (289766552035 : Int) * (2199023255552 : Int) = (289766552035 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) = N3.frac (289766552035) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (72441638013 : Int) * (549755813888 : Int) = (72441638013 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) = N3.frac (72441638013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P08AtanValue.lo = N3.frac (1178468319805) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082P08AtanValue.hi = N3.frac (1178468319807) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((289766552035 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1909256703517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1909256703517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213248496175318316831 : Int) * (-1909256703517 : Int) * (468123245770484169670330941440000 : Int) = (-407146120837645832090904037994627 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-407146120837645832090904037994627) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1178468319805 : Int) * (365721285758190757554946048 : Int) = (213997823240524542039296875 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.lo) = N3.frac (213997823240524542039296875) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407146120837645832090904037994627 : Int) * 365721285758190757554946048 + (213997823240524542039296875 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (-133228907089774418280604037994627 : Int) * 468123245770484169670330941440000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.lo)) = N3.frac (-133228907089774418280604037994627) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((72441638013 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-477314175875 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-477314175875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (936246491540968339340661882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (213248496175318316831 : Int) * (-477314175875 : Int) * (936246491540968339340661882880 : Int) = (-814292241668041215311847253217 : Int) * 212877805902500845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-814292241668041215311847253217) (936246491540968339340661882880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1178468319807 : Int) * (365721285758190757554946048 : Int) = (213997823240887721633765625 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.hi) = N3.frac (213997823240887721633765625) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (936246491540968339340661882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (936246491540968339340661882880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-814292241668041215311847253217 : Int) * 365721285758190757554946048 + (213997823240887721633765625 : Int) * 936246491540968339340661882880) * (936246491540968339340661882880 : Int) = (-266457814171368647929407253217 : Int) * 936246491540968339340661882880 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.hi)) = N3.frac (-266457814171368647929407253217) (936246491540968339340661882880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-312923431649 : Int) * 468123245770484169670330941440000 ≤ (-133228907089774418280604037994627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72793801119886272918778122600448 rfl
  have hInt80 : (-133228907089774418280604037994627 : Int) * 1099511627776 < ((-312923431649 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395329444650597896751552818839551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.lo))) = N3.frac (-312923431649) 1099511627776 := root129_rdn_cert (-312923431649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (936246491540968339340661882880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-312923431639 : Int)-1) * 936246491540968339340661882880 < (-266457814171368647929407253217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713581696437110456308683767807 rfl
  have hInt84 : (-266457814171368647929407253217 : Int) * 1099511627776 ≤ (-312923431639 : Int) * 936246491540968339340661882880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222664795103857883031978115072 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.hi))) = N3.frac (-312923431639) 1099511627776 := root129_rup_cert (-312923431639 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P08.g.lo = N3.frac (-312923431649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-312923431649 : Int) * 1099511627776 = (-312923431649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.lo))) = q11EdgeS004G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P08.g.hi = N3.frac (-312923431639) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-312923431639 : Int) * 1099511627776 = (-312923431639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P08AtanValue.hi))) = q11EdgeS004G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P08.l.lo = N3.frac (289766552035) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (289766552035 : Int) * 2199023255552 = (289766552035 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.lo) = q11EdgeS004G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P08.l.hi = N3.frac (72441638013) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (72441638013 : Int) * 549755813888 = (72441638013 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P08LogValue.hi) = q11EdgeS004G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P08.a.lo = N3.frac (1178468319805) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1178468319805 : Int) * 1099511627776 = (1178468319805 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082P08AtanValue.lo = q11EdgeS004G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P08.a.hi = N3.frac (1178468319807) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1178468319807 : Int) * 1099511627776 = (1178468319807 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082P08AtanValue.hi = q11EdgeS004G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P08_exact : edge (q11EdgeS004G000082X - pinnedEdge 8) q11EdgeS004G000082Y = q11EdgeS004G000082P08 := by
  rw [q11EdgeS004G000082P08U_exact]
  exact q11EdgeS004G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
