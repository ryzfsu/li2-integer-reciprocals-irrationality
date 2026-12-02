/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082P05U : Rat := ((3827003355773147644837 : Rat) / 2501459855859200502500)
def q11EdgeS000G031082P05LogArgument : Rat := ((14665093760377016674901477136986999892756569 : Rat) / 6257301410475132154537379778496252506250000)
def q11EdgeS000G031082P05AtanArgument : Rat := ((3827003355773147644837 : Rat) / 138344046775000000000)
theorem q11EdgeS000G031082P05U_exact : q11EdgeS000G031082X - pinnedEdge 5 = q11EdgeS000G031082P05U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (28 : Int) * 5002919711718401005000) * (2501459855859200502500 : Int) = (3827003355773147644837 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 5) = N3.frac (3827003355773147644837) (2501459855859200502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P05U = N3.frac (3827003355773147644837) (2501459855859200502500) := rfl
  have hInt9 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827003355773147644837 : Int) * 2501459855859200502500 = (3827003355773147644837 : Int) * 2501459855859200502500 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 5) = q11EdgeS000G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P05LogArgument_exact : q11EdgeS000G031082P05U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P05LogArgument := by
  have hBridge1 : q11EdgeS000G031082P05U = N3.frac (3827003355773147644837) (2501459855859200502500) := rfl
  have hInt2 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827003355773147644837 : Int) * (3827003355773147644837 : Int) * (6257301410475132154537379778496252506250000 : Int) = (14645954685098933287000852136986999892756569 : Int) * 2501459855859200502500 * 2501459855859200502500 := rfl
  have hBridge6 : (q11EdgeS000G031082P05U * q11EdgeS000G031082P05U) = N3.frac (14645954685098933287000852136986999892756569) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05U ^ 2) = (q11EdgeS000G031082P05U * q11EdgeS000G031082P05U) := pow_two q11EdgeS000G031082P05U
  have hBridge8 : (q11EdgeS000G031082P05U ^ 2) = N3.frac (14645954685098933287000852136986999892756569) (6257301410475132154537379778496252506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14645954685098933287000852136986999892756569 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 6257301410475132154537379778496252506250000) * (6257301410475132154537379778496252506250000 : Int) = (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P05U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P05LogArgument = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := rfl
  have hInt23 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 = (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P05U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P05AtanArgument_exact : q11EdgeS000G031082P05U / q11EdgeS000G031082Y = q11EdgeS000G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P05U = N3.frac (3827003355773147644837) (2501459855859200502500) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827003355773147644837 : Int) * 1000583942343680201 * (138344046775000000000 : Int) = (3827003355773147644837 : Int) * 2501459855859200502500 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P05U / q11EdgeS000G031082Y) = N3.frac (3827003355773147644837) (138344046775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P05AtanArgument = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hInt10 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827003355773147644837 : Int) * 138344046775000000000 = (3827003355773147644837 : Int) * 138344046775000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P05U / q11EdgeS000G031082Y) = q11EdgeS000G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P05LogK : Int := 1
def q11EdgeS000G031082P05LogDown : Rat := ((1288450088481 : Rat) / 1099511627776)
def q11EdgeS000G031082P05LogUp : Rat := ((644225044241 : Rat) / 549755813888)
def q11EdgeS000G031082P05LogY : Rat := ((188938460705 : Rat) / 2387961716257)
theorem q11EdgeS000G031082P05LogK_exact : logRed q11EdgeS000G031082P05LogArgument = q11EdgeS000G031082P05LogK := by
  have hBridge1 : q11EdgeS000G031082P05LogArgument = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := rfl
  have hInt2 : (6257301410475132154537379778496252506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2867254179604288588774405347235888383975529 : Int) * 14665093760377016674901477136986999892756569 + (-6719917840035282150123621823389527272140616 : Int) * 6257301410475132154537379778496252506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P05LogArgument.num = (14665093760377016674901477136986999892756569 : Int) ∧ q11EdgeS000G031082P05LogArgument.den = (6257301410475132154537379778496252506250000 : Nat) := N3.canonical hInt2 (2867254179604288588774405347235888383975529) (-6719917840035282150123621823389527272140616) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14665093760377016674901477136986999892756569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14665093760377016674901477136986999892756569 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14665093760377016674901477136986999892756569 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6257301410475132154537379778496252506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6257301410475132154537379778496252506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6257301410475132154537379778496252506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12514602820950264309074759556992505012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14665093760377016674901477136986999892756569 : Int) * 1 * (12514602820950264309074759556992505012500000 : Int) = (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P05LogArgument / pow2z (1 : Int)) = N3.frac (14665093760377016674901477136986999892756569) (12514602820950264309074759556992505012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12514602820950264309074759556992505012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12514602820950264309074759556992505012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14665093760377016674901477136986999892756569 : Int) * 3 ≤ (4 : Int) * 12514602820950264309074759556992505012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6063130002670007211594606817009020371730293 rfl
  have hBridge42 : (q11EdgeS000G031082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12514602820950264309074759556992505012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12514602820950264309074759556992505012499999 rfl
  have hInt45 : (2 : Int) * 12514602820950264309074759556992505012500000 ≤ (14665093760377016674901477136986999892756569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18966075639230521406554912296975989653269707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14665093760377016674901477136986999892756569 : Int) - (Nat.log2 6257301410475132154537379778496252506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G031082P05LogDown_exact : rdn (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK) = q11EdgeS000G031082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogArgument = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := rfl
  have hInt10 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12514602820950264309074759556992505012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14665093760377016674901477136986999892756569 : Int) * 1 * (12514602820950264309074759556992505012500000 : Int) = (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK) = N3.frac (14665093760377016674901477136986999892756569) (12514602820950264309074759556992505012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12514602820950264309074759556992505012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288450088481 : Int) * 12514602820950264309074759556992505012500000 ≤ (14665093760377016674901477136986999892756569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1854246151907848864630942626051601894360544 rfl
  have hInt18 : (14665093760377016674901477136986999892756569 : Int) * 1099511627776 < ((1288450088481 : Int)+1) * 12514602820950264309074759556992505012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10660356669042415444443816930940903118139455 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK)) = N3.frac (1288450088481) 1099511627776 := root129_rdn_cert (1288450088481 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P05LogDown = N3.frac (1288450088481) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288450088481 : Int) * 1099511627776 = (1288450088481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK)) = q11EdgeS000G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P05LogUp_exact : rup (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK) = q11EdgeS000G031082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogArgument = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := rfl
  have hInt10 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12514602820950264309074759556992505012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14665093760377016674901477136986999892756569 : Int) * 1 * (12514602820950264309074759556992505012500000 : Int) = (14665093760377016674901477136986999892756569 : Int) * 6257301410475132154537379778496252506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK) = N3.frac (14665093760377016674901477136986999892756569) (12514602820950264309074759556992505012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12514602820950264309074759556992505012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288450088482 : Int)-1) * 12514602820950264309074759556992505012500000 < (14665093760377016674901477136986999892756569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854246151907848864630942626051601894360543 rfl
  have hInt18 : (14665093760377016674901477136986999892756569 : Int) * 1099511627776 ≤ (1288450088482 : Int) * 12514602820950264309074759556992505012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10660356669042415444443816930940903118139456 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK)) = N3.frac (1288450088482) 1099511627776 := root129_rup_cert (1288450088482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P05LogUp = N3.frac (644225044241) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288450088482 : Int) * 549755813888 = (644225044241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P05LogArgument / pow2z q11EdgeS000G031082P05LogK)) = q11EdgeS000G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P05LogY_exact : logCoordinate q11EdgeS000G031082P05LogDown = q11EdgeS000G031082P05LogY := by
  have hBridge1 : q11EdgeS000G031082P05LogDown = N3.frac (1288450088481) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288450088481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188938460705 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P05LogDown - (1 : Rat)) = N3.frac (188938460705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288450088481 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387961716257 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P05LogDown + (1 : Rat)) = N3.frac (2387961716257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188938460705 : Int) * 1099511627776 * (2387961716257 : Int) = (188938460705 : Int) * 1099511627776 * (2387961716257 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P05LogDown - (1 : Rat)) / (q11EdgeS000G031082P05LogDown + (1 : Rat))) = N3.frac (188938460705) (2387961716257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P05LogDown = ((q11EdgeS000G031082P05LogDown - (1 : Rat)) / (q11EdgeS000G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P05LogDown = N3.frac (188938460705) (2387961716257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt23 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188938460705 : Int) * 2387961716257 = (188938460705 : Int) * 2387961716257 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P05LogDown = q11EdgeS000G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P05LogH0 : Rat := ((4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332 : Rat) / 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557)
def q11EdgeS000G031082P05LogH1 : Rat := ((245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991 : Rat) / 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093)
def q11EdgeS000G031082P05LogH2 : Rat := ((129075702008755967452531898555957520653239672512046063805044487455846604705632 : Rat) / 642491517754623320290031463734038045177432999666056691686182847489552473203785)
def q11EdgeS000G031082P05LogH3 : Rat := ((3234929867024683190924903139809929047373282968332399 : Rat) / 22534227486395882384922300752089601116307223305923893)
def q11EdgeS000G031082P05LogH4 : Rat := ((63047252418802020220863764 : Rat) / 564533754672598620830914851)
def q11EdgeS000G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P05LogP1 : Rat := ((35697741933574829097025 : Rat) / 5702361158309076978090049)
def q11EdgeS000G031082P05LogP2 : Rat := ((1274328779156106778011686164589436576863850625 : Rat) / 32516922779792038073480953466218760629591952822401)
def q11EdgeS000G031082P05LogP3 : Rat := ((45490659896842170543888567062419209501645289445242912386133231890625 : Rat) / 185423237447221737457440537874181254019461183164807126027758397543882387649)
def q11EdgeS000G031082P05LogP4 : Rat := ((1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625 : Rat) / 1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801)
def q11EdgeS000G031082P05LogP5 : Rat := ((57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625 : Rat) / 6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249)
def q11EdgeS000G031082P05LogP6 : Rat := ((2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625 : Rat) / 34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201)
theorem q11EdgeS000G031082P05LogH6_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 6 0 = q11EdgeS000G031082P05LogH6 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P05LogH5_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 5 1 = q11EdgeS000G031082P05LogH5 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5702361158309076978090049 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH6)) = q11EdgeS000G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 5 0 q11EdgeS000G031082P05LogH6 q11EdgeS000G031082P05LogH5 q11EdgeS000G031082P05LogH6_exact hBridge32
theorem q11EdgeS000G031082P05LogH4_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 4 2 = q11EdgeS000G031082P05LogH4 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH4 = N3.frac (63047252418802020220863764) (564533754672598620830914851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62725972741399846758990539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (1 : Int) * (62725972741399846758990539 : Int) = (35697741933574829097025 : Int) * 5702361158309076978090049 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH5) = N3.frac (35697741933574829097025) (62725972741399846758990539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62725972741399846758990539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564533754672598620830914851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62725972741399846758990539 + (35697741933574829097025 : Int) * 9) * (564533754672598620830914851 : Int) = (63047252418802020220863764 : Int) * 9 * 62725972741399846758990539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH5)) = N3.frac (63047252418802020220863764) (564533754672598620830914851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564533754672598620830914851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564533754672598620830914851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63047252418802020220863764 : Int) * 564533754672598620830914851 = (63047252418802020220863764 : Int) * 564533754672598620830914851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH5)) = q11EdgeS000G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 4 1 q11EdgeS000G031082P05LogH5 q11EdgeS000G031082P05LogH4 q11EdgeS000G031082P05LogH5_exact hBridge32
theorem q11EdgeS000G031082P05LogH3_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 3 3 = q11EdgeS000G031082P05LogH3 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH3 = N3.frac (3234929867024683190924903139809929047373282968332399) (22534227486395882384922300752089601116307223305923893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH4 = N3.frac (63047252418802020220863764) (564533754672598620830914851) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564533754672598620830914851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3219175355199411769274614393155657302329603329417699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (63047252418802020220863764 : Int) * (3219175355199411769274614393155657302329603329417699 : Int) = (2250644546467345950041249522038820720525662702100 : Int) * 5702361158309076978090049 * 564533754672598620830914851 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH4) = N3.frac (2250644546467345950041249522038820720525662702100) (3219175355199411769274614393155657302329603329417699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3219175355199411769274614393155657302329603329417699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22534227486395882384922300752089601116307223305923893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3219175355199411769274614393155657302329603329417699 + (2250644546467345950041249522038820720525662702100 : Int) * 7) * (22534227486395882384922300752089601116307223305923893 : Int) = (3234929867024683190924903139809929047373282968332399 : Int) * 7 * 3219175355199411769274614393155657302329603329417699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH4)) = N3.frac (3234929867024683190924903139809929047373282968332399) (22534227486395882384922300752089601116307223305923893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22534227486395882384922300752089601116307223305923893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22534227486395882384922300752089601116307223305923893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3234929867024683190924903139809929047373282968332399 : Int) * 22534227486395882384922300752089601116307223305923893 = (3234929867024683190924903139809929047373282968332399 : Int) * 22534227486395882384922300752089601116307223305923893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH4)) = q11EdgeS000G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 3 2 q11EdgeS000G031082P05LogH4 q11EdgeS000G031082P05LogH3 q11EdgeS000G031082P05LogH4_exact hBridge32
theorem q11EdgeS000G031082P05LogH2_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 2 4 = q11EdgeS000G031082P05LogH2 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH2 = N3.frac (129075702008755967452531898555957520653239672512046063805044487455846604705632) (642491517754623320290031463734038045177432999666056691686182847489552473203785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH3 = N3.frac (3234929867024683190924903139809929047373282968332399) (22534227486395882384922300752089601116307223305923893) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22534227486395882384922300752089601116307223305923893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128498303550924664058006292746807609035486599933211338337236569497910494640757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (3234929867024683190924903139809929047373282968332399 : Int) * (128498303550924664058006292746807609035486599933211338337236569497910494640757 : Int) = (115479691566260678905121161829982323550614515766945093561583591587222012975 : Int) * 5702361158309076978090049 * 22534227486395882384922300752089601116307223305923893 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH3) = N3.frac (115479691566260678905121161829982323550614515766945093561583591587222012975) (128498303550924664058006292746807609035486599933211338337236569497910494640757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128498303550924664058006292746807609035486599933211338337236569497910494640757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (642491517754623320290031463734038045177432999666056691686182847489552473203785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128498303550924664058006292746807609035486599933211338337236569497910494640757 + (115479691566260678905121161829982323550614515766945093561583591587222012975 : Int) * 5) * (642491517754623320290031463734038045177432999666056691686182847489552473203785 : Int) = (129075702008755967452531898555957520653239672512046063805044487455846604705632 : Int) * 5 * 128498303550924664058006292746807609035486599933211338337236569497910494640757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH3)) = N3.frac (129075702008755967452531898555957520653239672512046063805044487455846604705632) (642491517754623320290031463734038045177432999666056691686182847489552473203785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (642491517754623320290031463734038045177432999666056691686182847489552473203785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (642491517754623320290031463734038045177432999666056691686182847489552473203785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129075702008755967452531898555957520653239672512046063805044487455846604705632 : Int) * 642491517754623320290031463734038045177432999666056691686182847489552473203785 = (129075702008755967452531898555957520653239672512046063805044487455846604705632 : Int) * 642491517754623320290031463734038045177432999666056691686182847489552473203785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH3)) = q11EdgeS000G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 2 3 q11EdgeS000G031082P05LogH3 q11EdgeS000G031082P05LogH2 q11EdgeS000G031082P05LogH3_exact hBridge32
theorem q11EdgeS000G031082P05LogH1_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 1 5 = q11EdgeS000G031082P05LogH1 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH1 = N3.frac (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991) (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH2 = N3.frac (129075702008755967452531898555957520653239672512046063805044487455846604705632) (642491517754623320290031463734038045177432999666056691686182847489552473203785) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (642491517754623320290031463734038045177432999666056691686182847489552473203785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (129075702008755967452531898555957520653239672512046063805044487455846604705632 : Int) * (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) = (921542220040715340345558462703085226557359474552762753722387257815065417036022562201301311698388960 : Int) * 5702361158309076978090049 * 642491517754623320290031463734038045177432999666056691686182847489552473203785 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH2) = N3.frac (921542220040715340345558462703085226557359474552762753722387257815065417036022562201301311698388960) (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 + (921542220040715340345558462703085226557359474552762753722387257815065417036022562201301311698388960 : Int) * 3) * (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) = (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991 : Int) * 3 * 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH2)) = N3.frac (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991) (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991 : Int) * 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 = (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991 : Int) * 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH2)) = q11EdgeS000G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 1 4 q11EdgeS000G031082P05LogH2 q11EdgeS000G031082P05LogH1 q11EdgeS000G031082P05LogH2_exact hBridge32
theorem q11EdgeS000G031082P05LogH0_exact : hsum (q11EdgeS000G031082P05LogY ^ 2) 0 6 = q11EdgeS000G031082P05LogH0 := by
  have hBridge1 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt2 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge6 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge8 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P05LogH0 = N3.frac (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332) (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P05LogH1 = N3.frac (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991) (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093) := rfl
  have hInt19 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35697741933574829097025 : Int) * (245169453912508097560276008692084370227802244371979663217836591953830644876186305682659205086448897991 : Int) * (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) = (8751995895764181763290159253614866771841154851152295031557196480151243225603891327572171313384207332935607863698972866576775 : Int) * 5702361158309076978090049 * 732743735077402146659791350688143855003734654692280701392342614088046738377450849361373711324251527093 := rfl
  have hBridge23 : ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH1) = N3.frac (8751995895764181763290159253614866771841154851152295031557196480151243225603891327572171313384207332935607863698972866576775) (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 + (8751995895764181763290159253614866771841154851152295031557196480151243225603891327572171313384207332935607863698972866576775 : Int) * 1) * (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) = (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332 : Int) * 1 * 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH1)) = N3.frac (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332) (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332 : Int) * 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 = (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332 : Int) * 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P05LogY ^ 2) * q11EdgeS000G031082P05LogH1)) = q11EdgeS000G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 0 5 q11EdgeS000G031082P05LogH1 q11EdgeS000G031082P05LogH0 q11EdgeS000G031082P05LogH1_exact hBridge32
theorem q11EdgeS000G031082P05LogP0_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P05LogP0 := by
  have hBridge1 : q11EdgeS000G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P05LogP1_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P05LogP1 := by
  have hBridge1 : q11EdgeS000G031082P05LogP1 = N3.frac (35697741933574829097025) (5702361158309076978090049) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35697741933574829097025 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 1 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP0 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35697741933574829097025 : Int) * 5702361158309076978090049 = (35697741933574829097025 : Int) * 5702361158309076978090049 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP0 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 0 q11EdgeS000G031082P05LogP0 q11EdgeS000G031082P05LogP1 q11EdgeS000G031082P05LogP0_exact hBridge19
theorem q11EdgeS000G031082P05LogP2_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P05LogP2 := by
  have hBridge1 : q11EdgeS000G031082P05LogP2 = N3.frac (1274328779156106778011686164589436576863850625) (32516922779792038073480953466218760629591952822401) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP1 = N3.frac (35697741933574829097025) (5702361158309076978090049) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32516922779792038073480953466218760629591952822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35697741933574829097025 : Int) * (35697741933574829097025 : Int) * (32516922779792038073480953466218760629591952822401 : Int) = (1274328779156106778011686164589436576863850625 : Int) * 5702361158309076978090049 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP1 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (1274328779156106778011686164589436576863850625) (32516922779792038073480953466218760629591952822401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32516922779792038073480953466218760629591952822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32516922779792038073480953466218760629591952822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1274328779156106778011686164589436576863850625 : Int) * 32516922779792038073480953466218760629591952822401 = (1274328779156106778011686164589436576863850625 : Int) * 32516922779792038073480953466218760629591952822401 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP1 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 1 q11EdgeS000G031082P05LogP1 q11EdgeS000G031082P05LogP2 q11EdgeS000G031082P05LogP1_exact hBridge19
theorem q11EdgeS000G031082P05LogP3_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P05LogP3 := by
  have hBridge1 : q11EdgeS000G031082P05LogP3 = N3.frac (45490659896842170543888567062419209501645289445242912386133231890625) (185423237447221737457440537874181254019461183164807126027758397543882387649) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP2 = N3.frac (1274328779156106778011686164589436576863850625) (32516922779792038073480953466218760629591952822401) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (32516922779792038073480953466218760629591952822401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185423237447221737457440537874181254019461183164807126027758397543882387649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1274328779156106778011686164589436576863850625 : Int) * (35697741933574829097025 : Int) * (185423237447221737457440537874181254019461183164807126027758397543882387649 : Int) = (45490659896842170543888567062419209501645289445242912386133231890625 : Int) * 32516922779792038073480953466218760629591952822401 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP2 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (45490659896842170543888567062419209501645289445242912386133231890625) (185423237447221737457440537874181254019461183164807126027758397543882387649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185423237447221737457440537874181254019461183164807126027758397543882387649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185423237447221737457440537874181254019461183164807126027758397543882387649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45490659896842170543888567062419209501645289445242912386133231890625 : Int) * 185423237447221737457440537874181254019461183164807126027758397543882387649 = (45490659896842170543888567062419209501645289445242912386133231890625 : Int) * 185423237447221737457440537874181254019461183164807126027758397543882387649 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP2 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 2 q11EdgeS000G031082P05LogP2 q11EdgeS000G031082P05LogP3 q11EdgeS000G031082P05LogP2_exact hBridge19
theorem q11EdgeS000G031082P05LogP4_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P05LogP4 := by
  have hBridge1 : q11EdgeS000G031082P05LogP4 = N3.frac (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625) (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP3 = N3.frac (45490659896842170543888567062419209501645289445242912386133231890625) (185423237447221737457440537874181254019461183164807126027758397543882387649) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (185423237447221737457440537874181254019461183164807126027758397543882387649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45490659896842170543888567062419209501645289445242912386133231890625 : Int) * (35697741933574829097025 : Int) * (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 : Int) = (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625 : Int) * 185423237447221737457440537874181254019461183164807126027758397543882387649 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP3 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625) (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625 : Int) * 1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 = (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625 : Int) * 1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP3 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 3 q11EdgeS000G031082P05LogP3 q11EdgeS000G031082P05LogP4 q11EdgeS000G031082P05LogP3_exact hBridge19
theorem q11EdgeS000G031082P05LogP5_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P05LogP5 := by
  have hBridge1 : q11EdgeS000G031082P05LogP5 = N3.frac (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625) (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP4 = N3.frac (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625) (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1623913837385493560658881481846089361588306672531215282841167106295479085897157902312890625 : Int) * (35697741933574829097025 : Int) * (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 : Int) = (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625 : Int) * 1057350267066958364588443507486499069269458376179337231446381838510889954368615944244406509847404801 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP4 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625) (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625 : Int) * 6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 = (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625 : Int) * 6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP4 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 4 q11EdgeS000G031082P05LogP4 q11EdgeS000G031082P05LogP5 q11EdgeS000G031082P05LogP4_exact hBridge19
theorem q11EdgeS000G031082P05LogP6_exact : (q11EdgeS000G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P05LogP6 := by
  have hBridge1 : q11EdgeS000G031082P05LogP6 = N3.frac (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625) (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201) := rfl
  have hBridge2 : q11EdgeS000G031082P05LogP5 = N3.frac (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625) (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249) := rfl
  have hBridge3 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hInt4 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge8 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge10 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge9.trans hBridge8
  have hInt11 : (6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57970057089348549491024738533681819361492176064230528098099487241225860117164445010703229039505440201986337890625 : Int) * (35697741933574829097025 : Int) * (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 : Int) = (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625 : Int) * 6029393093650352588760104661946225368795783137558073688078046150416034841839533100041674184106802798955547236841020332925249 * 5702361158309076978090049 := rfl
  have hBridge15 : (q11EdgeS000G031082P05LogP5 * (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625) (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625 : Int) * 34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 = (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625 : Int) * 34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 := rfl
  have hBridge19 : (q11EdgeS000G031082P05LogP5 * (q11EdgeS000G031082P05LogY ^ 2)) = q11EdgeS000G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05LogY ^ 2) 5 q11EdgeS000G031082P05LogP5 q11EdgeS000G031082P05LogP6 q11EdgeS000G031082P05LogP5_exact hBridge19
def q11EdgeS000G031082P05LogPositive : QI := ⟨((936477240217 : Rat) / 1099511627776), ((936477240219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P05LogPositive_exact : logPos q11EdgeS000G031082P05LogArgument q11EdgeS000G031082P05LogK = q11EdgeS000G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P05LogArgument q11EdgeS000G031082P05LogK q11EdgeS000G031082P05LogDown q11EdgeS000G031082P05LogUp q11EdgeS000G031082P05LogY q11EdgeS000G031082P05LogH0 q11EdgeS000G031082P05LogP6 q11EdgeS000G031082P05LogPositive
    q11EdgeS000G031082P05LogDown_exact q11EdgeS000G031082P05LogUp_exact q11EdgeS000G031082P05LogY_exact q11EdgeS000G031082P05LogH0_exact q11EdgeS000G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05LogDown = N3.frac (1288450088481) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P05LogUp = N3.frac (644225044241) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P05LogY = N3.frac (188938460705) (2387961716257) := rfl
  have hBridge7 : q11EdgeS000G031082P05LogH0 = N3.frac (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332) (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557) := rfl
  have hBridge8 : q11EdgeS000G031082P05LogP6 = N3.frac (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625) (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288450088481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288450088480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387961716257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387961716256 rfl
  have hInt15 : (0 : Int) * 2387961716257 ≤ (188938460705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188938460705 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G031082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188938460705 : Int) * (4187121409795458525774042689982349047347318869178897360869643178718463388620400329656452380899398547009129842994526063583774332 : Int) * (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) = (791108273951703442759416194490222552625825590651462134631897282349669687208836651846164674318264704932218574116864082194521278102169624060 : Int) * 2387961716257 * 4178369413899694344010752530728734180575477714327745065838085982238312145394796438328880209586014339676194235130827090717197557 := rfl
  have hBridge21 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0) = N3.frac (791108273951703442759416194490222552625825590651462134631897282349669687208836651846164674318264704932218574116864082194521278102169624060) (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (791108273951703442759416194490222552625825590651462134631897282349669687208836651846164674318264704932218574116864082194521278102169624060 : Int) * (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) = (1582216547903406885518832388980445105251651181302924269263794564699339374417673303692329348636529409864437148233728164389042556204339248120 : Int) * 1 * 9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) = N3.frac (1582216547903406885518832388980445105251651181302924269263794564699339374417673303692329348636529409864437148233728164389042556204339248120) (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82102367178042158729580078059643372591226124496550340216537835972541696088957890334321567618110372186015326195300901562531191473082877494990948277022710847946657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188938460705 : Int) * (2069400137850164518389637542343593689693723581711726733889864756164976291897982871240481891730994469889102354255153770299179511962890625 : Int) * (82102367178042158729580078059643372591226124496550340216537835972541696088957890334321567618110372186015326195300901562531191473082877494990948277022710847946657 : Int) = (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 2387961716257 * 34381776985408773632252830989755446743878608598000462167732557231430266732333288287990255421706633651339794488944216549103389319145728900777107747201 := rfl
  have hBridge31 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) = N3.frac (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625) (82102367178042158729580078059643372591226124496550340216537835972541696088957890334321567618110372186015326195300901562531191473082877494990948277022710847946657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387961716257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188938460705 : Int) * (188938460705 : Int) * (5702361158309076978090049 : Int) = (35697741933574829097025 : Int) * 2387961716257 * 2387961716257 := rfl
  have hBridge36 : (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) = N3.frac (35697741933574829097025) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G031082P05LogY ^ 2) = (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogY) := pow_two q11EdgeS000G031082P05LogY
  have hBridge38 : (q11EdgeS000G031082P05LogY ^ 2) = N3.frac (35697741933574829097025) (5702361158309076978090049) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5702361158309076978090049 - (35697741933574829097025 : Int) * 1) * (5702361158309076978090049 : Int) = (5666663416375502148993024 : Int) * 1 * 5702361158309076978090049 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2)) = N3.frac (5666663416375502148993024) (5702361158309076978090049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82102367178042158729580078059643372591226124496550340216537835972541696088957890334321567618110372186015326195300901562531191473082877494990948277022710847946657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5702361158309076978090049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81588392521879474559134606719338179317164435097902526852744125738619680620539355549469344248950734228351463353436888342986243754845690142365963658225114343800832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5666663416375502148993024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 5702361158309076978090049 * (81588392521879474559134606719338179317164435097902526852744125738619680620539355549469344248950734228351463353436888342986243754845690142365963658225114343800832 : Int) = (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 82102367178042158729580078059643372591226124496550340216537835972541696088957890334321567618110372186015326195300901562531191473082877494990948277022710847946657 * (5666663416375502148993024 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))) = N3.frac (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625) (81588392521879474559134606719338179317164435097902526852744125738619680620539355549469344248950734228351463353436888342986243754845690142365963658225114343800832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81588392521879474559134606719338179317164435097902526852744125738619680620539355549469344248950734228351463353436888342986243754845690142365963658225114343800832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * (40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 : Int) = (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 1 * 81588392521879474559134606719338179317164435097902526852744125738619680620539355549469344248950734228351463353436888342986243754845690142365963658225114343800832 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2)))) = N3.frac (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625) (40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G031082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G031082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G031082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644225044241 : Int) * 1099511627776 - (1288450088481 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288450088481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288450088481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288450088481 : Int) = (1 : Int) * 1099511627776 * (1288450088481 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) / q11EdgeS000G031082P05LogDown) = N3.frac (1) (1288450088481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1582216547903406885518832388980445105251651181302924269263794564699339374417673303692329348636529409864437148233728164389042556204339248120 : Int) * 40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 - (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149) * (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) = (1494314771464605183784119047311092154411766290139238985728311558780192935767817777673905150101337205200278567239452906808263621119147493981775875977128971765618105 : Int) * 9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 * 40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) = N3.frac (1494314771464605183784119047311092154411766290139238985728311558780192935767817777673905150101337205200278567239452906808263621119147493981775875977128971765618105) (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G031082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1494314771464605183784119047311092154411766290139238985728311558780192935767817777673905150101337205200278567239452906808263621119147493981775875977128971765618105 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) * (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Int) = (3827170868647745256935289693037698661673499529473685277366001506443436537316359588071154709588504533992554311277006163149423304150802434429584692593898760743489466271267779708941 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogK : Rat) * L2.lo)) = N3.frac (3827170868647745256935289693037698661673499529473685277366001506443436537316359588071154709588504533992554311277006163149423304150802434429584692593898760743489466271267779708941) (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1582216547903406885518832388980445105251651181302924269263794564699339374417673303692329348636529409864437148233728164389042556204339248120 : Int) * 40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 + (390989276628124892035545782673277849948683556428372938148748204030440779624023646586632862506080563079714470867160360173404124314741687769775390625 : Int) * 9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149) * (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) = (1494314771464785820829921241011212576563361344505915277531381467077617657438079841314091449026060229582756376459595734893804249205547606687209286636878607996086855 : Int) * 9977786196771669296971632382141094204752156314633737666411479262221733489095845821708983642291980666037377355369099262476949311239047584149 * 40794196260939737279567303359669089658582217548951263426372062869309840310269677774734672124475367114175731676718444171493121877422845071182981829112557171900416 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) = N3.frac (1494314771464785820829921241011212576563361344505915277531381467077617657438079841314091449026060229582756376459595734893804249205547606687209286636878607996086855) (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288450088481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1494314771464785820829921241011212576563361344505915277531381467077617657438079841314091449026060229582756376459595734893804249205547606687209286636878607996086855 : Int) * 1288450088481 + (1 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) * (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) = (1494314771472099615458463455907821937275217229146694479947480759151513023600891498467984932616664744837889051777986319837577476101132241097128678144011666213235271 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 * 1288450088481 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) / q11EdgeS000G031082P05LogDown)) = N3.frac (1494314771472099615458463455907821937275217229146694479947480759151513023600891498467984932616664744837889051777986319837577476101132241097128678144011666213235271) (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G031082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1494314771472099615458463455907821937275217229146694479947480759151513023600891498467984932616664744837889051777986319837577476101132241097128678144011666213235271 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096) * (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Int) = (3827170868651318880441725024350358336401431022319000759472354165966984582324335007743591593337035796964229322816125513026155390808949630111618094712852165961165836320994743089139 : Int) * 9423459336277079311580047076083559711132492253807741851491946522810573111672295565963709260753809803374594017321960603614911153684677211443268802525000706708996096 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) / q11EdgeS000G031082P05LogDown)) + ((q11EdgeS000G031082P05LogK : Rat) * L2.hi)) = N3.frac (3827170868651318880441725024350358336401431022319000759472354165966984582324335007743591593337035796964229322816125513026155390808949630111618094712852165961165836320994743089139) (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936477240217 : Int) * 4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 ≤ (3827170868647745256935289693037698661673499529473685277366001506443436537316359588071154709588504533992554311277006163149423304150802434429584692593898760743489466271267779708941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1822551382087396827134452854109652098085067563078332499327020630345008036374907399560222546651280191046254100103993872302742930249215472043671240052645125015085646959102411145216 rfl
  have hInt114 : (3827170868647745256935289693037698661673499529473685277366001506443436537316359588071154709588504533992554311277006163149423304150802434429584692593898760743489466271267779708941 : Int) * 1099511627776 < ((936477240217 : Int)+1) * 4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2670904188265672150021255018320939347424124071008153292590754773064269455992024308758349145221225856858043736830077002681479078305566065700502192547853411432914353040897588854783 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogK : Rat) * L2.lo))) = N3.frac (936477240217) 1099511627776 := root129_rdn_cert (936477240217 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936477240219 : Int)-1) * 4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 < (3827170868651318880441725024350358336401431022319000759472354165966984582324335007743591593337035796964229322816125513026155390808949630111618094712852165961165836320994743089139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258336410353615792839046737701706284342399436001860530452264796597295130245786462210140453990281061782655747674484546267036098256578415713123959837623830313313217478148556324863 rfl
  have hInt118 : (3827170868651318880441725024350358336401431022319000759472354165966984582324335007743591593337035796964229322816125513026155390808949630111618094712852165961165836320994743089139 : Int) * 1099511627776 ≤ (936477240219 : Int) * 4493455570353068977155707872430591445509191634086485791917775403409277492366931708318571691872506047904297836934070874984222008554781537744173432600498536448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3235119159999453184316661134728885161166792198084625261465510606811982362121145246108431237882224986121642089259586328717185910298203122031049472762874706134686782521851443675136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) / q11EdgeS000G031082P05LogDown)) + ((q11EdgeS000G031082P05LogK : Rat) * L2.hi))) = N3.frac (936477240219) 1099511627776 := root129_rup_cert (936477240219 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G031082P05LogPositive.lo = N3.frac (936477240217) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G031082P05LogPositive.hi = N3.frac (936477240219) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936477240217 : Int) * 1099511627776 = (936477240217 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogK : Rat) * L2.lo))) = q11EdgeS000G031082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936477240219 : Int) * 1099511627776 = (936477240219 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P05LogY * q11EdgeS000G031082P05LogP6) / ((1 : Rat) - (q11EdgeS000G031082P05LogY ^ 2))))) + ((q11EdgeS000G031082P05LogUp - q11EdgeS000G031082P05LogDown) / q11EdgeS000G031082P05LogDown)) + ((q11EdgeS000G031082P05LogK : Rat) * L2.hi))) = q11EdgeS000G031082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G031082P05LogValue : QI := ⟨((936477240217 : Rat) / 1099511627776), ((936477240219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P05LogValue_exact : logI q11EdgeS000G031082P05LogArgument = q11EdgeS000G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P05LogArgument q11EdgeS000G031082P05LogK q11EdgeS000G031082P05LogPositive q11EdgeS000G031082P05LogValue q11EdgeS000G031082P05LogK_exact q11EdgeS000G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05LogArgument = N3.frac (14665093760377016674901477136986999892756569) (6257301410475132154537379778496252506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6257301410475132154537379778496252506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6257301410475132154537379778496252506249999 rfl
  have hInt7 : (0 : Int) * 6257301410475132154537379778496252506250000 < (14665093760377016674901477136986999892756569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14665093760377016674901477136986999892756568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P05LogPositive.lo = N3.frac (936477240217) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P05LogPositive.hi = N3.frac (936477240219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P05LogValue.lo = N3.frac (936477240217) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P05LogValue.hi = N3.frac (936477240219) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (936477240217 : Int) * 1099511627776 = (936477240217 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P05LogPositive.lo = q11EdgeS000G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936477240219 : Int) * 1099511627776 = (936477240219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P05LogPositive.hi = q11EdgeS000G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P05AtanMagnitude : Rat := ((3827003355773147644837 : Rat) / 138344046775000000000)
def q11EdgeS000G031082P05AtanReduced : Rat := ((138344046775000000000 : Rat) / 3827003355773147644837)
def q11EdgeS000G031082P05AtanRatio : Rat := ((138344046775000000000 : Rat) / 3827003355773147644837)
def q11EdgeS000G031082P05AtanDown : Rat := ((39746734957 : Rat) / 1099511627776)
def q11EdgeS000G031082P05AtanUp : Rat := ((19873367479 : Rat) / 549755813888)
def q11EdgeS000G031082P05AtanIndex : Nat := 0
theorem q11EdgeS000G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P05AtanArgument = q11EdgeS000G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P05AtanArgument = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt5 : (0 : Int) * 138344046775000000000 ≤ (3827003355773147644837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827003355773147644837 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P05AtanMagnitude = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hInt8 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827003355773147644837 : Int) * 138344046775000000000 = (3827003355773147644837 : Int) * 138344046775000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P05AtanArgument = q11EdgeS000G031082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P05AtanMagnitude = q11EdgeS000G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P05AtanMagnitude = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt5 : (1 : Int) * 138344046775000000000 < (3827003355773147644837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3688659308998147644836 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 138344046775000000000 * (3827003355773147644837 : Int) = (138344046775000000000 : Int) * 1 * (3827003355773147644837 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P05AtanMagnitude) = N3.frac (138344046775000000000) (3827003355773147644837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P05AtanReduced = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hInt14 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (138344046775000000000 : Int) * 3827003355773147644837 = (138344046775000000000 : Int) * 3827003355773147644837 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P05AtanMagnitude) = q11EdgeS000G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P05AtanIndex_exact : atIdx q11EdgeS000G031082P05AtanReduced = q11EdgeS000G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P05AtanReduced = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827003355773147644837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827003355773147644836 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (138344046775000000000 : Int) * 8 < (1 : Int) * 3827003355773147644837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2720250981573147644836 rfl
  have hBridge13 : q11EdgeS000G031082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P05AtanIndex]
theorem q11EdgeS000G031082P05AtanRatio_exact : (q11EdgeS000G031082P05AtanReduced - (q11EdgeS000G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P05AtanReduced * ((q11EdgeS000G031082P05AtanIndex : Rat) / 4)) = q11EdgeS000G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P05AtanReduced = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((138344046775000000000 : Int) * 1 - (0 : Int) * 3827003355773147644837) * (3827003355773147644837 : Int) = (138344046775000000000 : Int) * 3827003355773147644837 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P05AtanReduced - ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (138344046775000000000) (3827003355773147644837) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138344046775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827003355773147644837 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P05AtanReduced * ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P05AtanReduced * ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (138344046775000000000 : Int) * 1 * (3827003355773147644837 : Int) = (138344046775000000000 : Int) * 3827003355773147644837 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P05AtanReduced - ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P05AtanReduced * ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (138344046775000000000) (3827003355773147644837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P05AtanRatio = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hInt35 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827003355773147644837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (138344046775000000000 : Int) * 3827003355773147644837 = (138344046775000000000 : Int) * 3827003355773147644837 := rfl
  have hBridge38 : ((q11EdgeS000G031082P05AtanReduced - ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P05AtanReduced * ((q11EdgeS000G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P05AtanDown_exact : rdn q11EdgeS000G031082P05AtanRatio = q11EdgeS000G031082P05AtanDown := by
  have hBridge1 : q11EdgeS000G031082P05AtanRatio = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hInt2 : 0 < (3827003355773147644837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39746734957 : Int) * 3827003355773147644837 ≤ (138344046775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1234457965434991532991 rfl
  have hInt4 : (138344046775000000000 : Int) * 1099511627776 < ((39746734957 : Int)+1) * 3827003355773147644837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2592545390338156111845 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P05AtanRatio) = N3.frac (39746734957) 1099511627776 := root129_rdn_cert (39746734957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39746734957 : Int) * 1099511627776 = (39746734957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P05AtanRatio) = q11EdgeS000G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P05AtanUp_exact : rup q11EdgeS000G031082P05AtanRatio = q11EdgeS000G031082P05AtanUp := by
  have hBridge1 : q11EdgeS000G031082P05AtanRatio = N3.frac (138344046775000000000) (3827003355773147644837) := rfl
  have hInt2 : 0 < (3827003355773147644837 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39746734958 : Int)-1) * 3827003355773147644837 < (138344046775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234457965434991532990 rfl
  have hInt4 : (138344046775000000000 : Int) * 1099511627776 ≤ (39746734958 : Int) * 3827003355773147644837 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2592545390338156111846 rfl
  have hBridge5 : (rup q11EdgeS000G031082P05AtanRatio) = N3.frac (39746734958) 1099511627776 := root129_rup_cert (39746734958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P05AtanUp = N3.frac (19873367479) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39746734958 : Int) * 549755813888 = (19873367479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P05AtanRatio) = q11EdgeS000G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P05AtanH0 : Rat := ((8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G031082P05AtanH1 : Rat := ((2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G031082P05AtanH2 : Rat := ((1223283278406511942942016738858024037370052988134991851111351704271425261213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G031082P05AtanH3 : Rat := ((144541759758321774420350258803758354645683868123439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082P05AtanH4 : Rat := ((13283965789303242869641295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P05AtanP1 : Rat := ((1579802939742005791849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P05AtanP2 : Rat := ((2495777328417483582986717483559461514838801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P05AtanP3 : Rat := ((3942836360375390016237863314539938493237520811430144599594733049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P05AtanP4 : Rat := ((6228904473042711706635204583281261001136901819781469792957578933501491951513015117601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P05AtanP5 : Rat := ((9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P05AtanP6 : Rat := ((15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P05AtanH6_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 6 0 = q11EdgeS000G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P05AtanH5_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 5 1 = q11EdgeS000G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1579802939742005791849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH6)) = q11EdgeS000G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 5 0 q11EdgeS000G031082P05AtanH6 q11EdgeS000G031082P05AtanH5 q11EdgeS000G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_078b7b49554f6d28 : q11EdgeS000G031082P05AtanH4 = N3.frac (13283965789303242869641295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanH4_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 4 2 = q11EdgeS000G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH4 = N3.frac (13283965789303242869641295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_078b7b49554f6d28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1579802939742005791849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1579802939742005791849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH5) = N3.frac (-1579802939742005791849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1579802939742005791849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283965789303242869641295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH5)) = N3.frac (13283965789303242869641295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283965789303242869641295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283965789303242869641295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH5)) = q11EdgeS000G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 4 1 q11EdgeS000G031082P05AtanH5 q11EdgeS000G031082P05AtanH4 q11EdgeS000G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_27d709a8bdcde893 : q11EdgeS000G031082P05AtanH3 = N3.frac (144541759758321774420350258803758354645683868123439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanH3_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 3 3 = q11EdgeS000G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH3 = N3.frac (144541759758321774420350258803758354645683868123439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27d709a8bdcde893
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH4 = N3.frac (13283965789303242869641295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_078b7b49554f6d28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1579802939742005791849 : Int) * (13283965789303242869641295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20986048205373497402077090736237757179064804455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH4) = N3.frac (-20986048205373497402077090736237757179064804455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20986048205373497402077090736237757179064804455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144541759758321774420350258803758354645683868123439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH4)) = N3.frac (144541759758321774420350258803758354645683868123439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144541759758321774420350258803758354645683868123439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144541759758321774420350258803758354645683868123439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH4)) = q11EdgeS000G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 3 2 q11EdgeS000G031082P05AtanH4 q11EdgeS000G031082P05AtanH3 q11EdgeS000G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c405e84d2f5ed081 : q11EdgeS000G031082P05AtanH2 = N3.frac (1223283278406511942942016738858024037370052988134991851111351704271425261213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanH2_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 2 4 = q11EdgeS000G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH2 = N3.frac (1223283278406511942942016738858024037370052988134991851111351704271425261213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c405e84d2f5ed081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH3 = N3.frac (144541759758321774420350258803758354645683868123439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_27d709a8bdcde893
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1579802939742005791849 : Int) * (144541759758321774420350258803758354645683868123439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-228347496981679491841685831363698819678670479962417373384278644872048711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH3) = N3.frac (-228347496981679491841685831363698819678670479962417373384278644872048711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-228347496981679491841685831363698819678670479962417373384278644872048711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223283278406511942942016738858024037370052988134991851111351704271425261213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH3)) = N3.frac (1223283278406511942942016738858024037370052988134991851111351704271425261213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223283278406511942942016738858024037370052988134991851111351704271425261213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223283278406511942942016738858024037370052988134991851111351704271425261213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH3)) = q11EdgeS000G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 2 3 q11EdgeS000G031082P05AtanH3 q11EdgeS000G031082P05AtanH2 q11EdgeS000G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2cf8710c8ea754ea : q11EdgeS000G031082P05AtanH1 = N3.frac (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanH1_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 1 5 = q11EdgeS000G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH1 = N3.frac (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cf8710c8ea754ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH2 = N3.frac (1223283278406511942942016738858024037370052988134991851111351704271425261213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c405e84d2f5ed081
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1579802939742005791849 : Int) * (1223283278406511942942016738858024037370052988134991851111351704271425261213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1932546519363846081848062967775868514979216315077634390026957068859697313383794681577173731252837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH2) = N3.frac (-1932546519363846081848062967775868514979216315077634390026957068859697313383794681577173731252837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1932546519363846081848062967775868514979216315077634390026957068859697313383794681577173731252837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH2)) = N3.frac (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH2)) = q11EdgeS000G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 1 4 q11EdgeS000G031082P05AtanH2 q11EdgeS000G031082P05AtanH1 q11EdgeS000G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58ecc0d9ca7ea443 : q11EdgeS000G031082P05AtanH0 = N3.frac (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanH0_exact : hsum (-q11EdgeS000G031082P05AtanDown ^ 2) 0 6 = q11EdgeS000G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge8 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (-1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P05AtanH0 = N3.frac (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58ecc0d9ca7ea443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P05AtanH1 = N3.frac (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2cf8710c8ea754ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1579802939742005791849 : Int) * (2465132479969287299084402007658056823851144507006856314898806099965804085963256040594944036680492443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3894423538708981282641210454312998881726005206289444089054392513125759811012798451568561362008349704421639273579475497107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH1) = N3.frac (-3894423538708981282641210454312998881726005206289444089054392513125759811012798451568561362008349704421639273579475497107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3894423538708981282641210454312998881726005206289444089054392513125759811012798451568561362008349704421639273579475497107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH1)) = N3.frac (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P05AtanDown ^ 2)) * q11EdgeS000G031082P05AtanH1)) = q11EdgeS000G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P05AtanDown ^ 2) 0 5 q11EdgeS000G031082P05AtanH1 q11EdgeS000G031082P05AtanH0 q11EdgeS000G031082P05AtanH1_exact hBridge33
theorem q11EdgeS000G031082P05AtanP0_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_63109345bf5ff762 : q11EdgeS000G031082P05AtanP1 = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP1_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP1 = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63109345bf5ff762
  have hBridge2 : q11EdgeS000G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP0 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1579802939742005791849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1579802939742005791849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP0 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 0 q11EdgeS000G031082P05AtanP0 q11EdgeS000G031082P05AtanP1 q11EdgeS000G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dcfbba0a56cf37a5 : q11EdgeS000G031082P05AtanP2 = N3.frac (2495777328417483582986717483559461514838801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP2_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP2 = N3.frac (2495777328417483582986717483559461514838801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcfbba0a56cf37a5
  have hBridge2 : q11EdgeS000G031082P05AtanP1 = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63109345bf5ff762
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1579802939742005791849 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2495777328417483582986717483559461514838801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP1 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (2495777328417483582986717483559461514838801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2495777328417483582986717483559461514838801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2495777328417483582986717483559461514838801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP1 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 1 q11EdgeS000G031082P05AtanP1 q11EdgeS000G031082P05AtanP2 q11EdgeS000G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fefaef513fb70c2b : q11EdgeS000G031082P05AtanP3 = N3.frac (3942836360375390016237863314539938493237520811430144599594733049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP3_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP3 = N3.frac (3942836360375390016237863314539938493237520811430144599594733049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fefaef513fb70c2b
  have hBridge2 : q11EdgeS000G031082P05AtanP2 = N3.frac (2495777328417483582986717483559461514838801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcfbba0a56cf37a5
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2495777328417483582986717483559461514838801 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3942836360375390016237863314539938493237520811430144599594733049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP2 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (3942836360375390016237863314539938493237520811430144599594733049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3942836360375390016237863314539938493237520811430144599594733049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3942836360375390016237863314539938493237520811430144599594733049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP2 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 2 q11EdgeS000G031082P05AtanP2 q11EdgeS000G031082P05AtanP3 q11EdgeS000G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4819efc3de38b143 : q11EdgeS000G031082P05AtanP4 = N3.frac (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP4_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP4 = N3.frac (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4819efc3de38b143
  have hBridge2 : q11EdgeS000G031082P05AtanP3 = N3.frac (3942836360375390016237863314539938493237520811430144599594733049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fefaef513fb70c2b
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3942836360375390016237863314539938493237520811430144599594733049 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP3 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP3 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 3 q11EdgeS000G031082P05AtanP3 q11EdgeS000G031082P05AtanP4 q11EdgeS000G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce3faef2ca928ae1 : q11EdgeS000G031082P05AtanP5 = N3.frac (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP5_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP5 = N3.frac (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce3faef2ca928ae1
  have hBridge2 : q11EdgeS000G031082P05AtanP4 = N3.frac (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4819efc3de38b143
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6228904473042711706635204583281261001136901819781469792957578933501491951513015117601 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP4 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP4 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 4 q11EdgeS000G031082P05AtanP4 q11EdgeS000G031082P05AtanP5 q11EdgeS000G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3fc474c5fda23309 : q11EdgeS000G031082P05AtanP6 = N3.frac (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanP6_exact : (q11EdgeS000G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P05AtanP6 = N3.frac (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fc474c5fda23309
  have hBridge2 : q11EdgeS000G031082P05AtanP5 = N3.frac (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce3faef2ca928ae1
  have hBridge3 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39746734957 : Int) * (39746734957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1579802939742005791849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P05AtanDown ^ 2) = (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanDown) := pow_two q11EdgeS000G031082P05AtanDown
  have hBridge10 : (q11EdgeS000G031082P05AtanDown ^ 2) = N3.frac (1579802939742005791849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9840441597885005422543837375814083557419885972077043640695623287330704986103802229242805525304037862234249 : Int) * (1579802939742005791849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P05AtanP5 * (q11EdgeS000G031082P05AtanDown ^ 2)) = N3.frac (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P05AtanP5 * (q11EdgeS000G031082P05AtanDown ^ 2)) = q11EdgeS000G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P05AtanDown ^ 2) 5 q11EdgeS000G031082P05AtanP5 q11EdgeS000G031082P05AtanP6 q11EdgeS000G031082P05AtanP5_exact hBridge19
def q11EdgeS000G031082P05AtanSeries : QI := ⟨((5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Rat) / (45045 * 2 ^ 520)), ((5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P05AtanShifted : QI := ⟨((5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Rat) / (45045 * 2 ^ 520)), ((5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P05AtanPositive : QI := ⟨((4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G031082P05AtanValue : QI := ⟨((843689695551 : Rat) / 549755813888), ((13182651493 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_4f88d2fa62c92aed : q11EdgeS000G031082P05AtanSeries.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_983f8c3669388efe : q11EdgeS000G031082P05AtanSeries.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanSeries_exact : atser q11EdgeS000G031082P05AtanRatio = q11EdgeS000G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P05AtanRatio q11EdgeS000G031082P05AtanDown q11EdgeS000G031082P05AtanUp q11EdgeS000G031082P05AtanH0 q11EdgeS000G031082P05AtanP6 q11EdgeS000G031082P05AtanSeries
    q11EdgeS000G031082P05AtanDown_exact q11EdgeS000G031082P05AtanUp_exact q11EdgeS000G031082P05AtanH0_exact q11EdgeS000G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05AtanDown = N3.frac (39746734957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P05AtanUp = N3.frac (19873367479) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P05AtanH0 = N3.frac (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58ecc0d9ca7ea443
  have hBridge7 : q11EdgeS000G031082P05AtanP6 = N3.frac (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3fc474c5fda23309
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39746734957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39746734957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39746734957 : Int) * (8943601404032429281875118720536123145670704566946970027869180277900218250477341940940152587753669236220982851611990589050733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (355478954567130037699536187758058239615286596421890680371939211974551579294177148860408192304582775136320029685063850146177790777573481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) = N3.frac (355478954567130037699536187758058239615286596421890680371939211974551579294177148860408192304582775136320029685063850146177790777573481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39746734957 : Int) * (15545958564698252410548193434847435609559522386761778828092519543611175000493165123577900227899757220814478697102012101572836401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) = N3.frac (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat)) = N3.frac (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((355478954567130037699536187758058239615286596421890680371939211974551579294177148860408192304582775136320029685063850146177790777573481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) - ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat))) = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((355478954567130037699536187758058239615286596421890680371939211974551579294177148860408192304582775136320029685063850146177790777573481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (617901094723565575243145395530048470904286071822128468578047440174255975407946178456886951900921547020360008441836358992622091261268769757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5586719924575649703234513690338564337488985400602693316903925587604482109224402736271912552972290904422108439639341932569422449172316554634009454329515805950533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) + ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat))) = N3.frac (5586719924575649703234513690338564337488985400602693316903925587604482109224402736271912552972290904422108439639341932569422449172316554634009454329515805950533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19873367479 : Int) * 1099511627776 - (39746734957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P05AtanUp - q11EdgeS000G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5586719924575649703234513690338564337488985400602693316903925587604482109224402736271912552972290904422108439639341932569422449172316554634009454329515805950533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) + ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P05AtanUp - q11EdgeS000G031082P05AtanDown)) = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P05AtanSeries.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f88d2fa62c92aed
  have hBridge52 : q11EdgeS000G031082P05AtanSeries.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_983f8c3669388efe
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) - ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat))) = q11EdgeS000G031082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanH0) + ((q11EdgeS000G031082P05AtanDown * q11EdgeS000G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P05AtanUp - q11EdgeS000G031082P05AtanDown)) = q11EdgeS000G031082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6c3429d096449d5d : q11EdgeS000G031082P05AtanShifted.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db8c5307bcf42ebc : q11EdgeS000G031082P05AtanShifted.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanShifted_exact : atanS q11EdgeS000G031082P05AtanReduced = q11EdgeS000G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P05AtanReduced q11EdgeS000G031082P05AtanRatio q11EdgeS000G031082P05AtanIndex q11EdgeS000G031082P05AtanSeries q11EdgeS000G031082P05AtanShifted
    q11EdgeS000G031082P05AtanIndex_exact q11EdgeS000G031082P05AtanRatio_exact q11EdgeS000G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05AtanSeries.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f88d2fa62c92aed
  have hBridge5 : q11EdgeS000G031082P05AtanSeries.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_983f8c3669388efe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P05AtanSeries.lo) = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P05AtanSeries.hi) = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P05AtanShifted.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c3429d096449d5d
  have hBridge17 : q11EdgeS000G031082P05AtanShifted.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db8c5307bcf42ebc
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P05AtanSeries.lo) = q11EdgeS000G031082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P05AtanSeries.hi) = q11EdgeS000G031082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_16d894d958d9276e : q11EdgeS000G031082P05AtanPositive.lo = N3.frac (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8d17bbd3a480ef6 : q11EdgeS000G031082P05AtanPositive.hi = N3.frac (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P05AtanPositive_exact : atanP q11EdgeS000G031082P05AtanMagnitude = q11EdgeS000G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P05AtanMagnitude q11EdgeS000G031082P05AtanReduced q11EdgeS000G031082P05AtanShifted q11EdgeS000G031082P05AtanPositive
    q11EdgeS000G031082P05AtanReduced_exact q11EdgeS000G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05AtanMagnitude = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt7 : (1 : Int) * 138344046775000000000 < (3827003355773147644837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3688659308998147644836 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P05AtanShifted.lo = N3.frac (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c3429d096449d5d
  have hBridge24 : q11EdgeS000G031082P05AtanShifted.hi = N3.frac (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db8c5307bcf42ebc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5586719924716268866683497560401148384705018576845138920240269213094932834470727606247048895330610092834603435480236336681786210500642008698482995141137646928453 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P05AtanShifted.hi) = N3.frac (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5586719924575649698952459103904254901053987809579457413537223109877131821978533975864318643395223887715881862965955611718327590670390586815138361888923231534523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P05AtanShifted.lo) = N3.frac (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P05AtanPositive.lo = N3.frac (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d894d958d9276e
  have hBridge46 : q11EdgeS000G031082P05AtanPositive.hi = N3.frac (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d17bbd3a480ef6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P05AtanShifted.hi) = q11EdgeS000G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P05AtanShifted.lo) = q11EdgeS000G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P05AtanValue_exact : atanI q11EdgeS000G031082P05AtanArgument = q11EdgeS000G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P05AtanArgument q11EdgeS000G031082P05AtanMagnitude q11EdgeS000G031082P05AtanPositive q11EdgeS000G031082P05AtanValue
    q11EdgeS000G031082P05AtanMagnitude_exact q11EdgeS000G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05AtanArgument = N3.frac (3827003355773147644837) (138344046775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt7 : (0 : Int) * 138344046775000000000 ≤ (3827003355773147644837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827003355773147644837 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P05AtanPositive.lo = N3.frac (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d894d958d9276e
  have hBridge10 : q11EdgeS000G031082P05AtanPositive.hi = N3.frac (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d17bbd3a480ef6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687379391102 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1817276892888206878144787051308622516231556380098608548183196917157935901009492766817582815849446161420613770353511040535527437277080605465970491904657864640112748749737951232 rfl
  have hInt13 : (4525716369588960102496144446543211596279665963099855409686987365658487877200947753803447094093760694539839419546032175570701959377258270416975201662470699115248402250872561807 : Int) * 1099511627776 < ((1687379391102 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1131720705765427332550095546563361560000416439181588520662300276359871036171478539676755210326960893756620043377007827436676389145107545135773178600610973759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P05AtanPositive.lo) = N3.frac (1687379391102) 1099511627776 := root129_rdn_cert (1687379391102 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687379391104 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1817276998901686028659498568789959762624372818894317429404664792182300308736574499099008987526105955102049558634118881064793807575885405563285736480810985145878453218101428223 rfl
  have hInt17 : (4525716369591642200284079712713681867775092714637221035075758430148905147726071877313431343851064976676534772482743845035496869821457347260409536095565343775154283994512187249 : Int) * 1099511627776 ≤ (1687379391104 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1131720599751948182035384029082024313607600000385879639440832401335506628444396807395329038650301100075184255096399986907410018846302745038457934024457853254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G031082P05AtanPositive.hi) = N3.frac (1687379391104) 1099511627776 := root129_rup_cert (1687379391104 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P05AtanValue.lo = N3.frac (843689695551) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G031082P05AtanValue.hi = N3.frac (13182651493) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687379391102 : Int) * 549755813888 = (843689695551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P05AtanPositive.lo) = q11EdgeS000G031082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687379391104 : Int) * 8589934592 = (13182651493 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P05AtanPositive.hi) = q11EdgeS000G031082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P05 : EV := ⟨⟨((-436234269407 : Rat) / 549755813888), ((-218117134703 : Rat) / 274877906944)⟩, ⟨((936477240217 : Rat) / 2199023255552), ((936477240219 : Rat) / 2199023255552)⟩, ⟨((843689695551 : Rat) / 549755813888), ((13182651493 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS000G031082P05AtU_exact : edge q11EdgeS000G031082P05U q11EdgeS000G031082Y = q11EdgeS000G031082P05 := by
  refine q11Edge082_exact q11EdgeS000G031082P05U q11EdgeS000G031082Y q11EdgeS000G031082P05LogArgument q11EdgeS000G031082P05AtanArgument q11EdgeS000G031082P05LogValue q11EdgeS000G031082P05AtanValue q11EdgeS000G031082P05
    q11EdgeS000G031082P05LogArgument_exact q11EdgeS000G031082P05AtanArgument_exact q11EdgeS000G031082P05LogValue_exact q11EdgeS000G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P05U = N3.frac (3827003355773147644837) (2501459855859200502500) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (2501459855859200502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501459855859200502499 rfl
  have hInt18 : (0 : Int) * 2501459855859200502500 ≤ (3827003355773147644837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827003355773147644837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P05LogValue.lo = N3.frac (936477240217) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P05LogValue.hi = N3.frac (936477240219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (936477240217 : Int) * (2199023255552 : Int) = (936477240217 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) = N3.frac (936477240217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936477240219 : Int) * (2199023255552 : Int) = (936477240219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) = N3.frac (936477240219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P05AtanValue.lo = N3.frac (843689695551) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G031082P05AtanValue.hi = N3.frac (13182651493) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((936477240217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262546015335 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1262546015335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1100153679172827150227892862976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827003355773147644837 : Int) * (-1262546015335 : Int) * (1100153679172827150227892862976000 : Int) = (-966353567501012185435918827115079 : Int) * 2501459855859200502500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (-966353567501012185435918827115079) (1100153679172827150227892862976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (843689695551 : Int) * (4297475309268856055577706496 : Int) = (364748270952790791868828125 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.lo) = N3.frac (364748270952790791868828125) (4297475309268856055577706496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1100153679172827150227892862976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1100153679172827150227892862976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-966353567501012185435918827115079 : Int) * 4297475309268856055577706496 + (364748270952790791868828125 : Int) * 1100153679172827150227892862976000) * (1100153679172827150227892862976000 : Int) = (-872978010137097742717498827115079 : Int) * 1100153679172827150227892862976000 * 4297475309268856055577706496 := rfl
  have hBridge57 : ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.lo)) = N3.frac (-872978010137097742717498827115079) (1100153679172827150227892862976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936477240219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262546015333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262546015333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827003355773147644837 : Int) * (-1262546015333 : Int) * (5500768395864135751139464314880000 : Int) = (-4831767837497406920468047840285721 : Int) * 2501459855859200502500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4831767837497406920468047840285721) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67148051707325875868401664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (13182651493 : Int) * (67148051707325875868401664 : Int) = (5699191733644111203359375 : Int) * 1000583942343680201 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.hi) = N3.frac (5699191733644111203359375) (67148051707325875868401664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67148051707325875868401664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4831767837497406920468047840285721 : Int) * 67148051707325875868401664 + (5699191733644111203359375 : Int) * 5500768395864135751139464314880000) * (5500768395864135751139464314880000 : Int) = (-4364890050677281330688847840285721 : Int) * 5500768395864135751139464314880000 * 67148051707325875868401664 := rfl
  have hBridge77 : ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.hi)) = N3.frac (-4364890050677281330688847840285721) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1100153679172827150227892862976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-872468538814 : Int) * 1100153679172827150227892862976000 ≤ (-872978010137097742717498827115079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268879912984968146138522185629696 rfl
  have hInt80 : (-872978010137097742717498827115079 : Int) * 1099511627776 < ((-872468538814 : Int)+1) * 1100153679172827150227892862976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831273766187859004089370677346303 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.lo))) = N3.frac (-872468538814) 1099511627776 := root129_rdn_cert (-872468538814 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-872468538812 : Int)-1) * 5500768395864135751139464314880000 < (-4364890050677281330688847840285721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4867744099732198340374567797653503 rfl
  have hInt84 : (-4364890050677281330688847840285721 : Int) * 1099511627776 ≤ (-872468538812 : Int) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633024296131937410764896517226496 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.hi))) = N3.frac (-872468538812) 1099511627776 := root129_rup_cert (-872468538812 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P05.g.lo = N3.frac (-436234269407) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-872468538814 : Int) * 549755813888 = (-436234269407 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.lo))) = q11EdgeS000G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P05.g.hi = N3.frac (-218117134703) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-872468538812 : Int) * 274877906944 = (-218117134703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P05AtanValue.hi))) = q11EdgeS000G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P05.l.lo = N3.frac (936477240217) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (936477240217 : Int) * 2199023255552 = (936477240217 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.lo) = q11EdgeS000G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P05.l.hi = N3.frac (936477240219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936477240219 : Int) * 2199023255552 = (936477240219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P05LogValue.hi) = q11EdgeS000G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P05.a.lo = N3.frac (843689695551) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843689695551 : Int) * 549755813888 = (843689695551 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G031082P05AtanValue.lo = q11EdgeS000G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P05.a.hi = N3.frac (13182651493) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (13182651493 : Int) * 8589934592 = (13182651493 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS000G031082P05AtanValue.hi = q11EdgeS000G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P05_exact : edge (q11EdgeS000G031082X - pinnedEdge 5) q11EdgeS000G031082Y = q11EdgeS000G031082P05 := by
  rw [q11EdgeS000G031082P05U_exact]
  exact q11EdgeS000G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
