/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G002.Coordinates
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
def q11EdgeS000G002082P05U : Rat := ((957122644140455079877 : Rat) / 625002297951175302500)
def q11EdgeS000G002082P05LogArgument : Rat := ((916091287605015213250094749039254450335129 : Rat) / 390627872444249707729074141085966506250000)
def q11EdgeS000G002082P05AtanArgument : Rat := ((957122644140455079877 : Rat) / 2744390387500000000)
theorem q11EdgeS000G002082P05U_exact : q11EdgeS000G002082X - pinnedEdge 5 = q11EdgeS000G002082P05U := by
  have hBridge1 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250004595902350605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007999309695466939129 : Int) * 32 - (28 : Int) * 1250004595902350605000) * (625002297951175302500 : Int) = (957122644140455079877 : Int) * 1250004595902350605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G002082X - pinnedEdge 5) = N3.frac (957122644140455079877) (625002297951175302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082P05U = N3.frac (957122644140455079877) (625002297951175302500) := rfl
  have hInt9 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (957122644140455079877 : Int) * 625002297951175302500 = (957122644140455079877 : Int) * 625002297951175302500 := rfl
  have hBridge12 : (q11EdgeS000G002082X - pinnedEdge 5) = q11EdgeS000G002082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G002082P05LogArgument_exact : q11EdgeS000G002082P05U ^ 2 + q11EdgeS000G002082Y ^ 2 = q11EdgeS000G002082P05LogArgument := by
  have hBridge1 : q11EdgeS000G002082P05U = N3.frac (957122644140455079877) (625002297951175302500) := rfl
  have hInt2 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957122644140455079877 : Int) * (957122644140455079877 : Int) * (390627872444249707729074141085966506250000 : Int) = (916083755926416210849938499039254450335129 : Int) * 625002297951175302500 * 625002297951175302500 := rfl
  have hBridge6 : (q11EdgeS000G002082P05U * q11EdgeS000G002082P05U) = N3.frac (916083755926416210849938499039254450335129) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05U ^ 2) = (q11EdgeS000G002082P05U * q11EdgeS000G002082P05U) := pow_two q11EdgeS000G002082P05U
  have hBridge8 : (q11EdgeS000G002082P05U ^ 2) = N3.frac (916083755926416210849938499039254450335129) (390627872444249707729074141085966506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt10 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097756155000000 : Int) * (1097756155000000 : Int) * (62500459591079953236651862573754641 : Int) = (1205068575840384025000000000000 : Int) * 250000919180470121 * 250000919180470121 := rfl
  have hBridge14 : (q11EdgeS000G002082Y * q11EdgeS000G002082Y) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G002082Y ^ 2) = (q11EdgeS000G002082Y * q11EdgeS000G002082Y) := pow_two q11EdgeS000G002082Y
  have hBridge16 : (q11EdgeS000G002082Y ^ 2) = N3.frac (1205068575840384025000000000000) (62500459591079953236651862573754641) := hBridge15.trans hBridge14
  have hInt17 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500459591079953236651862573754641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((916083755926416210849938499039254450335129 : Int) * 62500459591079953236651862573754641 + (1205068575840384025000000000000 : Int) * 390627872444249707729074141085966506250000) * (390627872444249707729074141085966506250000 : Int) = (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 * 62500459591079953236651862573754641 := rfl
  have hBridge21 : ((q11EdgeS000G002082P05U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G002082P05LogArgument = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := rfl
  have hInt23 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 = (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 := rfl
  have hBridge26 : ((q11EdgeS000G002082P05U ^ 2) + (q11EdgeS000G002082Y ^ 2)) = q11EdgeS000G002082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G002082P05AtanArgument_exact : q11EdgeS000G002082P05U / q11EdgeS000G002082Y = q11EdgeS000G002082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G002082P05U = N3.frac (957122644140455079877) (625002297951175302500) := rfl
  have hBridge2 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
  have hInt3 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097756155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (957122644140455079877 : Int) * 250000919180470121 * (2744390387500000000 : Int) = (957122644140455079877 : Int) * 625002297951175302500 * (1097756155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G002082P05U / q11EdgeS000G002082Y) = N3.frac (957122644140455079877) (2744390387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G002082P05AtanArgument = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hInt10 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (957122644140455079877 : Int) * 2744390387500000000 = (957122644140455079877 : Int) * 2744390387500000000 := rfl
  have hBridge13 : (q11EdgeS000G002082P05U / q11EdgeS000G002082Y) = q11EdgeS000G002082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G002082P05LogK : Int := 1
def q11EdgeS000G002082P05LogDown : Rat := ((1289274388593 : Rat) / 1099511627776)
def q11EdgeS000G002082P05LogUp : Rat := ((644637194297 : Rat) / 549755813888)
def q11EdgeS000G002082P05LogY : Rat := ((189762760817 : Rat) / 2388786016369)
theorem q11EdgeS000G002082P05LogK_exact : logRed q11EdgeS000G002082P05LogArgument = q11EdgeS000G002082P05LogK := by
  have hBridge1 : q11EdgeS000G002082P05LogArgument = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := rfl
  have hInt2 : (390627872444249707729074141085966506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-73990048733064938182737461084819435559031 : Int) * 916091287605015213250094749039254450335129 + (173519719905560653218681384006084294487746 : Int) * 390627872444249707729074141085966506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G002082P05LogArgument.num = (916091287605015213250094749039254450335129 : Int) ∧ q11EdgeS000G002082P05LogArgument.den = (390627872444249707729074141085966506250000 : Nat) := N3.canonical hInt2 (-73990048733064938182737461084819435559031) (173519719905560653218681384006084294487746) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916091287605015213250094749039254450335129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916091287605015213250094749039254450335129 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916091287605015213250094749039254450335129 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390627872444249707729074141085966506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390627872444249707729074141085966506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390627872444249707729074141085966506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781255744888499415458148282171933012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916091287605015213250094749039254450335129 : Int) * 1 * (781255744888499415458148282171933012500000 : Int) = (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G002082P05LogArgument / pow2z (1 : Int)) = N3.frac (916091287605015213250094749039254450335129) (781255744888499415458148282171933012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (781255744888499415458148282171933012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781255744888499415458148282171933012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916091287605015213250094749039254450335129 : Int) * 3 ≤ (4 : Int) * 781255744888499415458148282171933012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 376749116738952022082308881569968698994613 rfl
  have hBridge42 : (q11EdgeS000G002082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (781255744888499415458148282171933012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781255744888499415458148282171933012499999 rfl
  have hInt45 : (2 : Int) * 781255744888499415458148282171933012500000 ≤ (916091287605015213250094749039254450335129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185762373038046808833987682773897326005387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G002082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G002082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G002082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916091287605015213250094749039254450335129 : Int) - (Nat.log2 390627872444249707729074141085966506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G002082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G002082P05LogDown_exact : rdn (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK) = q11EdgeS000G002082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogArgument = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := rfl
  have hInt10 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781255744888499415458148282171933012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916091287605015213250094749039254450335129 : Int) * 1 * (781255744888499415458148282171933012500000 : Int) = (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK) = N3.frac (916091287605015213250094749039254450335129) (781255744888499415458148282171933012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781255744888499415458148282171933012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289274388593 : Int) * 781255744888499415458148282171933012500000 ≤ (916091287605015213250094749039254450335129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113180839813421425228696013539709092443104 rfl
  have hInt18 : (916091287605015213250094749039254450335129 : Int) * 1099511627776 < ((1289274388593 : Int)+1) * 781255744888499415458148282171933012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668074905075077990229452268632223920056895 rfl
  have hBridge19 : (rdn (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK)) = N3.frac (1289274388593) 1099511627776 := root129_rdn_cert (1289274388593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P05LogDown = N3.frac (1289274388593) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289274388593 : Int) * 1099511627776 = (1289274388593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK)) = q11EdgeS000G002082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P05LogUp_exact : rup (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK) = q11EdgeS000G002082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G002082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G002082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G002082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogArgument = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := rfl
  have hInt10 : (390627872444249707729074141085966506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781255744888499415458148282171933012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916091287605015213250094749039254450335129 : Int) * 1 * (781255744888499415458148282171933012500000 : Int) = (916091287605015213250094749039254450335129 : Int) * 390627872444249707729074141085966506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK) = N3.frac (916091287605015213250094749039254450335129) (781255744888499415458148282171933012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781255744888499415458148282171933012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289274388594 : Int)-1) * 781255744888499415458148282171933012500000 < (916091287605015213250094749039254450335129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113180839813421425228696013539709092443103 rfl
  have hInt18 : (916091287605015213250094749039254450335129 : Int) * 1099511627776 ≤ (1289274388594 : Int) * 781255744888499415458148282171933012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668074905075077990229452268632223920056896 rfl
  have hBridge19 : (rup (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK)) = N3.frac (1289274388594) 1099511627776 := root129_rup_cert (1289274388594 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G002082P05LogUp = N3.frac (644637194297) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289274388594 : Int) * 549755813888 = (644637194297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G002082P05LogArgument / pow2z q11EdgeS000G002082P05LogK)) = q11EdgeS000G002082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G002082P05LogY_exact : logCoordinate q11EdgeS000G002082P05LogDown = q11EdgeS000G002082P05LogY := by
  have hBridge1 : q11EdgeS000G002082P05LogDown = N3.frac (1289274388593) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289274388593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189762760817 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G002082P05LogDown - (1 : Rat)) = N3.frac (189762760817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289274388593 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388786016369 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G002082P05LogDown + (1 : Rat)) = N3.frac (2388786016369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189762760817 : Int) * 1099511627776 * (2388786016369 : Int) = (189762760817 : Int) * 1099511627776 * (2388786016369 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G002082P05LogDown - (1 : Rat)) / (q11EdgeS000G002082P05LogDown + (1 : Rat))) = N3.frac (189762760817) (2388786016369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G002082P05LogDown = ((q11EdgeS000G002082P05LogDown - (1 : Rat)) / (q11EdgeS000G002082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G002082P05LogDown = N3.frac (189762760817) (2388786016369) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt23 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189762760817 : Int) * 2388786016369 = (189762760817 : Int) * 2388786016369 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G002082P05LogDown = q11EdgeS000G002082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G002082P05LogH0 : Rat := ((3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404 : Rat) / 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495)
def q11EdgeS000G002082P05LogH1 : Rat := ((175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781 : Rat) / 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295)
def q11EdgeS000G002082P05LogH2 : Rat := ((18478278054960381925627536227479000083218411642995607864295603060226174896544 : Rat) / 91974765126031091308168235604368562367185331591415190237588882148579195414095)
def q11EdgeS000G002082P05LogH3 : Rat := ((3239526468704978134050764014303398867093195886533935 : Rat) / 22565357945753198232463521347003457497069257825787253)
def q11EdgeS000G002082P05LogH4 : Rat := ((63093374100536849249953172 : Rat) / 564923564568007557258471939)
def q11EdgeS000G002082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P05LogP1 : Rat := ((36009905392889950507489 : Rat) / 5706298632000076335944161)
def q11EdgeS000G002082P05LogP2 : Rat := ((1296713286404884740821274566867155928645085121 : Rat) / 32561844077565942615387476691202680370951309993921)
def q11EdgeS000G002082P05LogP3 : Rat := ((46694522765143309970942293713164508358052652036540661007599552971169 : Rat) / 185807606315214325875087344655290024984212791093768061086038145754705445281)
def q11EdgeS000G002082P05LogP4 : Rat := ((1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641 : Rat) / 1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241)
def q11EdgeS000G002082P05LogP5 : Rat := ((60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449 : Rat) / 6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801)
def q11EdgeS000G002082P05LogP6 : Rat := ((2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561 : Rat) / 34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961)
theorem q11EdgeS000G002082P05LogH6_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 6 0 = q11EdgeS000G002082P05LogH6 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G002082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G002082P05LogH5_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 5 1 = q11EdgeS000G002082P05LogH5 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706298632000076335944161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH6)) = q11EdgeS000G002082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 5 0 q11EdgeS000G002082P05LogH6 q11EdgeS000G002082P05LogH5 q11EdgeS000G002082P05LogH6_exact hBridge32
theorem q11EdgeS000G002082P05LogH4_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 4 2 = q11EdgeS000G002082P05LogH4 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH4 = N3.frac (63093374100536849249953172) (564923564568007557258471939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62769284952000839695385771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (1 : Int) * (62769284952000839695385771 : Int) = (36009905392889950507489 : Int) * 5706298632000076335944161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH5) = N3.frac (36009905392889950507489) (62769284952000839695385771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62769284952000839695385771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564923564568007557258471939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62769284952000839695385771 + (36009905392889950507489 : Int) * 9) * (564923564568007557258471939 : Int) = (63093374100536849249953172 : Int) * 9 * 62769284952000839695385771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH5)) = N3.frac (63093374100536849249953172) (564923564568007557258471939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564923564568007557258471939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564923564568007557258471939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63093374100536849249953172 : Int) * 564923564568007557258471939 = (63093374100536849249953172 : Int) * 564923564568007557258471939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH5)) = q11EdgeS000G002082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 4 1 q11EdgeS000G002082P05LogH5 q11EdgeS000G002082P05LogH4 q11EdgeS000G002082P05LogH5_exact hBridge32
theorem q11EdgeS000G002082P05LogH3_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 3 3 = q11EdgeS000G002082P05LogH3 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH3 = N3.frac (3239526468704978134050764014303398867093195886533935) (22565357945753198232463521347003457497069257825787253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH4 = N3.frac (63093374100536849249953172) (564923564568007557258471939) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564923564568007557258471939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3223622563679028318923360192429065356724179689398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (63093374100536849249953172 : Int) * (3223622563679028318923360192429065356724179689398179 : Int) = (2271986432278545018200545982047644338430885305108 : Int) * 5706298632000076335944161 * 564923564568007557258471939 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH4) = N3.frac (2271986432278545018200545982047644338430885305108) (3223622563679028318923360192429065356724179689398179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3223622563679028318923360192429065356724179689398179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22565357945753198232463521347003457497069257825787253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3223622563679028318923360192429065356724179689398179 + (2271986432278545018200545982047644338430885305108 : Int) * 7) * (22565357945753198232463521347003457497069257825787253 : Int) = (3239526468704978134050764014303398867093195886533935 : Int) * 7 * 3223622563679028318923360192429065356724179689398179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH4)) = N3.frac (3239526468704978134050764014303398867093195886533935) (22565357945753198232463521347003457497069257825787253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22565357945753198232463521347003457497069257825787253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22565357945753198232463521347003457497069257825787253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3239526468704978134050764014303398867093195886533935 : Int) * 22565357945753198232463521347003457497069257825787253 = (3239526468704978134050764014303398867093195886533935 : Int) * 22565357945753198232463521347003457497069257825787253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH4)) = q11EdgeS000G002082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 3 2 q11EdgeS000G002082P05LogH4 q11EdgeS000G002082P05LogH3 q11EdgeS000G002082P05LogH4_exact hBridge32
theorem q11EdgeS000G002082P05LogH2_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 2 4 = q11EdgeS000G002082P05LogH2 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH2 = N3.frac (18478278054960381925627536227479000083218411642995607864295603060226174896544) (91974765126031091308168235604368562367185331591415190237588882148579195414095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH3 = N3.frac (3239526468704978134050764014303398867093195886533935) (22565357945753198232463521347003457497069257825787253) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22565357945753198232463521347003457497069257825787253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18394953025206218261633647120873712473437066318283038047517776429715839082819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (3239526468704978134050764014303398867093195886533935 : Int) * (18394953025206218261633647120873712473437066318283038047517776429715839082819 : Int) = (16665005950832732798777821321057521956269064942513963355565326102067162745 : Int) * 5706298632000076335944161 * 22565357945753198232463521347003457497069257825787253 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH3) = N3.frac (16665005950832732798777821321057521956269064942513963355565326102067162745) (18394953025206218261633647120873712473437066318283038047517776429715839082819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18394953025206218261633647120873712473437066318283038047517776429715839082819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91974765126031091308168235604368562367185331591415190237588882148579195414095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18394953025206218261633647120873712473437066318283038047517776429715839082819 + (16665005950832732798777821321057521956269064942513963355565326102067162745 : Int) * 5) * (91974765126031091308168235604368562367185331591415190237588882148579195414095 : Int) = (18478278054960381925627536227479000083218411642995607864295603060226174896544 : Int) * 5 * 18394953025206218261633647120873712473437066318283038047517776429715839082819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH3)) = N3.frac (18478278054960381925627536227479000083218411642995607864295603060226174896544) (91974765126031091308168235604368562367185331591415190237588882148579195414095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91974765126031091308168235604368562367185331591415190237588882148579195414095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91974765126031091308168235604368562367185331591415190237588882148579195414095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18478278054960381925627536227479000083218411642995607864295603060226174896544 : Int) * 91974765126031091308168235604368562367185331591415190237588882148579195414095 = (18478278054960381925627536227479000083218411642995607864295603060226174896544 : Int) * 91974765126031091308168235604368562367185331591415190237588882148579195414095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH3)) = q11EdgeS000G002082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 2 3 q11EdgeS000G002082P05LogH3 q11EdgeS000G002082P05LogH2 q11EdgeS000G002082P05LogH3_exact hBridge32
theorem q11EdgeS000G002082P05LogH1_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 1 5 = q11EdgeS000G002082P05LogH1 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH1 = N3.frac (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781) (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH2 = N3.frac (18478278054960381925627536227479000083218411642995607864295603060226174896544) (91974765126031091308168235604368562367185331591415190237588882148579195414095) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91974765126031091308168235604368562367185331591415190237588882148579195414095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (18478278054960381925627536227479000083218411642995607864295603060226174896544 : Int) * (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) = (665401044582637882382569203510072872583892798807933617338928288431358147533554413545548604872218016 : Int) * 5706298632000076335944161 * 91974765126031091308168235604368562367185331591415190237588882148579195414095 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH2) = N3.frac (665401044582637882382569203510072872583892798807933617338928288431358147533554413545548604872218016) (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 + (665401044582637882382569203510072872583892798807933617338928288431358147533554413545548604872218016 : Int) * 3) * (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) = (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781 : Int) * 3 * 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH2)) = N3.frac (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781) (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781 : Int) * 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 = (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781 : Int) * 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH2)) = q11EdgeS000G002082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 1 4 q11EdgeS000G002082P05LogH2 q11EdgeS000G002082P05LogH1 q11EdgeS000G002082P05LogH2_exact hBridge32
theorem q11EdgeS000G002082P05LogH0_exact : hsum (q11EdgeS000G002082P05LogY ^ 2) 0 6 = q11EdgeS000G002082P05LogH0 := by
  have hBridge1 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt2 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge6 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge8 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G002082P05LogH0 = N3.frac (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404) (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G002082P05LogH1 = N3.frac (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781) (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295) := rfl
  have hInt19 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (36009905392889950507489 : Int) * (175610559850315819516316694221701963166768102239215736384747026195789900584980867869947754159269667781 : Int) * (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) = (6323719646202311048962727330689151739394634576035114877620120007036700446896073307227695768590390894875038426527305382511909 : Int) * 5706298632000076335944161 * 524835476417199544901802375054575670882552628321223408302224293722075627312341940369206616663192349295 := rfl
  have hBridge23 : ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH1) = N3.frac (6323719646202311048962727330689151739394634576035114877620120007036700446896073307227695768590390894875038426527305382511909) (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 + (6323719646202311048962727330689151739394634576035114877620120007036700446896073307227695768590390894875038426527305382511909 : Int) * 1) * (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) = (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404 : Int) * 1 * 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH1)) = N3.frac (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404) (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404 : Int) * 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 = (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404 : Int) * 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G002082P05LogY ^ 2) * q11EdgeS000G002082P05LogH1)) = q11EdgeS000G002082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 0 5 q11EdgeS000G002082P05LogH1 q11EdgeS000G002082P05LogH0 q11EdgeS000G002082P05LogH1_exact hBridge32
theorem q11EdgeS000G002082P05LogP0_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P05LogP0 := by
  have hBridge1 : q11EdgeS000G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G002082P05LogP1_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P05LogP1 := by
  have hBridge1 : q11EdgeS000G002082P05LogP1 = N3.frac (36009905392889950507489) (5706298632000076335944161) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (36009905392889950507489 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 1 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP0 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36009905392889950507489 : Int) * 5706298632000076335944161 = (36009905392889950507489 : Int) * 5706298632000076335944161 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP0 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 0 q11EdgeS000G002082P05LogP0 q11EdgeS000G002082P05LogP1 q11EdgeS000G002082P05LogP0_exact hBridge19
theorem q11EdgeS000G002082P05LogP2_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P05LogP2 := by
  have hBridge1 : q11EdgeS000G002082P05LogP2 = N3.frac (1296713286404884740821274566867155928645085121) (32561844077565942615387476691202680370951309993921) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP1 = N3.frac (36009905392889950507489) (5706298632000076335944161) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32561844077565942615387476691202680370951309993921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36009905392889950507489 : Int) * (36009905392889950507489 : Int) * (32561844077565942615387476691202680370951309993921 : Int) = (1296713286404884740821274566867155928645085121 : Int) * 5706298632000076335944161 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP1 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (1296713286404884740821274566867155928645085121) (32561844077565942615387476691202680370951309993921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32561844077565942615387476691202680370951309993921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32561844077565942615387476691202680370951309993921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1296713286404884740821274566867155928645085121 : Int) * 32561844077565942615387476691202680370951309993921 = (1296713286404884740821274566867155928645085121 : Int) * 32561844077565942615387476691202680370951309993921 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP1 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 1 q11EdgeS000G002082P05LogP1 q11EdgeS000G002082P05LogP2 q11EdgeS000G002082P05LogP1_exact hBridge19
theorem q11EdgeS000G002082P05LogP3_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P05LogP3 := by
  have hBridge1 : q11EdgeS000G002082P05LogP3 = N3.frac (46694522765143309970942293713164508358052652036540661007599552971169) (185807606315214325875087344655290024984212791093768061086038145754705445281) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP2 = N3.frac (1296713286404884740821274566867155928645085121) (32561844077565942615387476691202680370951309993921) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (32561844077565942615387476691202680370951309993921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185807606315214325875087344655290024984212791093768061086038145754705445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1296713286404884740821274566867155928645085121 : Int) * (36009905392889950507489 : Int) * (185807606315214325875087344655290024984212791093768061086038145754705445281 : Int) = (46694522765143309970942293713164508358052652036540661007599552971169 : Int) * 32561844077565942615387476691202680370951309993921 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP2 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (46694522765143309970942293713164508358052652036540661007599552971169) (185807606315214325875087344655290024984212791093768061086038145754705445281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185807606315214325875087344655290024984212791093768061086038145754705445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185807606315214325875087344655290024984212791093768061086038145754705445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46694522765143309970942293713164508358052652036540661007599552971169 : Int) * 185807606315214325875087344655290024984212791093768061086038145754705445281 = (46694522765143309970942293713164508358052652036540661007599552971169 : Int) * 185807606315214325875087344655290024984212791093768061086038145754705445281 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP2 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 2 q11EdgeS000G002082P05LogP2 q11EdgeS000G002082P05LogP3 q11EdgeS000G002082P05LogP2_exact hBridge19
theorem q11EdgeS000G002082P05LogP4_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P05LogP4 := by
  have hBridge1 : q11EdgeS000G002082P05LogP4 = N3.frac (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641) (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP3 = N3.frac (46694522765143309970942293713164508358052652036540661007599552971169) (185807606315214325875087344655290024984212791093768061086038145754705445281) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (185807606315214325875087344655290024984212791093768061086038145754705445281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46694522765143309970942293713164508358052652036540661007599552971169 : Int) * (36009905392889950507489 : Int) * (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 : Int) = (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641 : Int) * 185807606315214325875087344655290024984212791093768061086038145754705445281 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP3 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641) (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641 : Int) * 1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 = (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641 : Int) * 1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP3 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 3 q11EdgeS000G002082P05LogP3 q11EdgeS000G002082P05LogP4 q11EdgeS000G002082P05LogP3_exact hBridge19
theorem q11EdgeS000G002082P05LogP5_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P05LogP5 := by
  have hBridge1 : q11EdgeS000G002082P05LogP5 = N3.frac (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449) (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP4 = N3.frac (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641) (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1681465347138956641607158217970983659039233709603917469644504986148984929895629389335584641 : Int) * (36009905392889950507489 : Int) * (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 : Int) = (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449 : Int) * 1060273689731716252326873484958738729055661875396410925863079381256718439014832202766073973056954241 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP4 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449) (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449 : Int) * 6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 = (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449 : Int) * 6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP4 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 4 q11EdgeS000G002082P05LogP4 q11EdgeS000G002082P05LogP5 q11EdgeS000G002082P05LogP4_exact hBridge19
theorem q11EdgeS000G002082P05LogP6_exact : (q11EdgeS000G002082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P05LogP6 := by
  have hBridge1 : q11EdgeS000G002082P05LogP6 = N3.frac (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561) (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961) := rfl
  have hBridge2 : q11EdgeS000G002082P05LogP5 = N3.frac (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449) (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801) := rfl
  have hBridge3 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hInt4 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge8 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge10 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge9.trans hBridge8
  have hInt11 : (6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60549408071896687480875300276510693311839185286252762056498338829189817707218846798391965124260550987784463876449 : Int) * (36009905392889950507489 : Int) * (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 : Int) = (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561 : Int) * 6050238305261765834658179721788031706456409533182104305075524449536795363697891549642361263780583979157450783077413708136801 * 5706298632000076335944161 := rfl
  have hBridge15 : (q11EdgeS000G002082P05LogP5 * (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561) (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561 : Int) * 34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 = (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561 : Int) * 34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 := rfl
  have hBridge19 : (q11EdgeS000G002082P05LogP5 * (q11EdgeS000G002082P05LogY ^ 2)) = q11EdgeS000G002082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05LogY ^ 2) 5 q11EdgeS000G002082P05LogP5 q11EdgeS000G002082P05LogP6 q11EdgeS000G002082P05LogP5_exact hBridge19
def q11EdgeS000G002082P05LogPositive : QI := ⟨((937180439955 : Rat) / 1099511627776), ((937180439957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P05LogPositive_exact : logPos q11EdgeS000G002082P05LogArgument q11EdgeS000G002082P05LogK = q11EdgeS000G002082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G002082P05LogArgument q11EdgeS000G002082P05LogK q11EdgeS000G002082P05LogDown q11EdgeS000G002082P05LogUp q11EdgeS000G002082P05LogY q11EdgeS000G002082P05LogH0 q11EdgeS000G002082P05LogP6 q11EdgeS000G002082P05LogPositive
    q11EdgeS000G002082P05LogDown_exact q11EdgeS000G002082P05LogUp_exact q11EdgeS000G002082P05LogY_exact q11EdgeS000G002082P05LogH0_exact q11EdgeS000G002082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05LogDown = N3.frac (1289274388593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G002082P05LogUp = N3.frac (644637194297) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G002082P05LogY = N3.frac (189762760817) (2388786016369) := rfl
  have hBridge7 : q11EdgeS000G002082P05LogH0 = N3.frac (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404) (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495) := rfl
  have hBridge8 : q11EdgeS000G002082P05LogP6 = N3.frac (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561) (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289274388593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289274388592 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G002082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388786016369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388786016368 rfl
  have hInt15 : (0 : Int) * 2388786016369 ≤ (189762760817 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189762760817 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G002082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189762760817 : Int) * (3001191680750776399204761689615764846435317353501176745890004722527750405477352390380196521339979460577813176049847090910228404 : Int) * (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) = (569514419080279804829341701514041177186621862013933240358367353952033951839673588366140444172493958717320242343658246381820927447091646068 : Int) * 2388786016369 * 2994867961104574088155798962285075694695922718925141631012384602520713705030456317072968825571389069682938137623319785527716495 := rfl
  have hBridge21 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0) = N3.frac (569514419080279804829341701514041177186621862013933240358367353952033951839673588366140444172493958717320242343658246381820927447091646068) (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (569514419080279804829341701514041177186621862013933240358367353952033951839673588366140444172493958717320242343658246381820927447091646068 : Int) * (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) = (1139028838160559609658683403028082354373243724027866480716734707904067903679347176732280888344987917434640484687316492763641854894183292136 : Int) * 1 * 7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) = N3.frac (1139028838160559609658683403028082354373243724027866480716734707904067903679347176732280888344987917434640484687316492763641854894183292136) (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82471562952090903708095554072731359265836034345571190654050452017060300664320067101823571984707857107267247462947757994968460678379655937118661460787861076722609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189762760817 : Int) * (2180378456264486826626253382329124512498662169215326920930649487371594043577999981004687572984600237259386358175811610779603575745226561 : Int) * (82471562952090903708095554072731359265836034345571190654050452017060300664320067101823571984707857107267247462947757994968460678379655937118661460787861076722609 : Int) = (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 2388786016369 * 34524466564589674634867740339478428644890599600532222556955081360265245140476488642081764294696744441476230060132363527189878918332796626792485168961 := rfl
  have hBridge31 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) = N3.frac (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337) (82471562952090903708095554072731359265836034345571190654050452017060300664320067101823571984707857107267247462947757994968460678379655937118661460787861076722609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388786016369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189762760817 : Int) * (189762760817 : Int) * (5706298632000076335944161 : Int) = (36009905392889950507489 : Int) * 2388786016369 * 2388786016369 := rfl
  have hBridge36 : (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) = N3.frac (36009905392889950507489) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G002082P05LogY ^ 2) = (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogY) := pow_two q11EdgeS000G002082P05LogY
  have hBridge38 : (q11EdgeS000G002082P05LogY ^ 2) = N3.frac (36009905392889950507489) (5706298632000076335944161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706298632000076335944161 - (36009905392889950507489 : Int) * 1) * (5706298632000076335944161 : Int) = (5670288726607186385436672 : Int) * 1 * 5706298632000076335944161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2)) = N3.frac (5670288726607186385436672) (5706298632000076335944161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82471562952090903708095554072731359265836034345571190654050452017060300664320067101823571984707857107267247462947757994968460678379655937118661460787861076722609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706298632000076335944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81951121704439685170880920015210323381141879924052982968232937030632478916972093167442192659622240977167268503115154656321164427037324464365394746818324875706368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670288726607186385436672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 5706298632000076335944161 * (81951121704439685170880920015210323381141879924052982968232937030632478916972093167442192659622240977167268503115154656321164427037324464365394746818324875706368 : Int) = (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 82471562952090903708095554072731359265836034345571190654050452017060300664320067101823571984707857107267247462947757994968460678379655937118661460787861076722609 * (5670288726607186385436672 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))) = N3.frac (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337) (81951121704439685170880920015210323381141879924052982968232937030632478916972093167442192659622240977167268503115154656321164427037324464365394746818324875706368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81951121704439685170880920015210323381141879924052982968232937030632478916972093167442192659622240977167268503115154656321164427037324464365394746818324875706368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * (40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 : Int) = (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 1 * 81951121704439685170880920015210323381141879924052982968232937030632478916972093167442192659622240977167268503115154656321164427037324464365394746818324875706368 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2)))) = N3.frac (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337) (40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G002082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G002082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G002082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G002082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644637194297 : Int) * 1099511627776 - (1289274388593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289274388593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289274388593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289274388593 : Int) = (1 : Int) * 1099511627776 * (1289274388593 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) / q11EdgeS000G002082P05LogDown) = N3.frac (1) (1289274388593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1139028838160559609658683403028082354373243724027866480716734707904067903679347176732280888344987917434640484687316492763641854894183292136 : Int) * 40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 - (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655) * (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) = (1076437063383648819760050609507080329799694890047763046400666897231777639710779452832765232289486930958687630113412632904045652781801626669030038049848216937979627 : Int) * 7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 * 40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) = N3.frac (1076437063383648819760050609507080329799694890047763046400666897231777639710779452832765232289486930958687630113412632904045652781801626669030038049848216937979627) (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G002082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1076437063383648819760050609507080329799694890047763046400666897231777639710779452832765232289486930958687630113412632904045652781801626669030038049848216937979627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) * (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Int) = (549581780626213711251463673563455138462006405835173883913031456332074293039128193495717360891826592014493303414325597458590043804813158020170228977898842566094921288448314612987 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogK : Rat) * L2.lo)) = N3.frac (549581780626213711251463673563455138462006405835173883913031456332074293039128193495717360891826592014493303414325597458590043804813158020170228977898842566094921288448314612987) (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1139028838160559609658683403028082354373243724027866480716734707904067903679347176732280888344987917434640484687316492763641854894183292136 : Int) * 40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 + (413754635486657508972325067643758909238295356249294463067023909716559462491513885278623071268088925647414385074709231131221412246219370424518460337 : Int) * 7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655) * (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) = (1076437063383785358789761206485041197072017330487811683868229164404589757600985917455387431871628876572206099458876279651120306828074929735071290442088308029890837 : Int) * 7154098706358144773070111628943390042074298494527872362265193523158769167246446261479008363128802915989694743660673951947733344528261306655 * 40975560852219842585440460007605161690570939962026491484116468515316239458486046583721096329811120488583634251557577328160582213518662232182697373409162437853184 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) = N3.frac (1076437063383785358789761206485041197072017330487811683868229164404589757600985917455387431871628876572206099458876279651120306828074929735071290442088308029890837) (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289274388593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1076437063383785358789761206485041197072017330487811683868229164404589757600985917455387431871628876572206099458876279651120306828074929735071290442088308029890837 : Int) * 1289274388593 + (1 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) * (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) = (1076437063389029368599026552885223720116093046287889537911730262517680534460476551215632618613435606045938144388549696081549439277343766465281864583498518530990357 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 * 1289274388593 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) / q11EdgeS000G002082P05LogDown)) = N3.frac (1076437063389029368599026552885223720116093046287889537911730262517680534460476551215632618613435606045938144388549696081549439277343766465281864583498518530990357) (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G002082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1076437063389029368599026552885223720116093046287889537911730262517680534460476551215632618613435606045938144388549696081549439277343766465281864583498518530990357 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360) * (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Int) = (549581780626726840375698532163953305914150631159936356369964246170830593569044605437998565671890113664193896902022807585287592303639102925966120033852906063764224712006789325573 : Int) * 6760967540616274026597675901254851678944205093734371094879217305027179510650197686313980894418834880616299651507000259146496065230579268310145066612511802245775360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) / q11EdgeS000G002082P05LogDown)) + ((q11EdgeS000G002082P05LogK : Rat) * L2.hi)) = N3.frac (549581780626726840375698532163953305914150631159936356369964246170830593569044605437998565671890113664193896902022807585287592303639102925966120033852906063764224712006789325573) (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937180439955 : Int) * 644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 ≤ (549581780626213711251463673563455138462006405835173883913031456332074293039128193495717360891826592014493303414325597458590043804813158020170228977898842566094921288448314612987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439656287391157567004528277262223430709778743575730866757822929394108443519879806178700861932066685113186029404597662985473795721385600085551794046677218708401625369103839526912 rfl
  have hInt114 : (549581780626213711251463673563455138462006405835173883913031456332074293039128193495717360891826592014493303414325597458590043804813158020170228977898842566094921288448314612987 : Int) * 1099511627776 < ((937180439955 : Int)+1) * 644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205119822363049474411418292300197574438556245374461689135046762934075637619703560817490248146633845951448260480637194492333827686987209163386295954668587627598374630896160473087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogK : Rat) * L2.lo))) = N3.frac (937180439955) 1099511627776 := root129_rdn_cert (937180439955 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937180439957 : Int)-1) * 644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 < (549581780626726840375698532163953305914150631159936356369964246170830593569044605437998565671890113664193896902022807585287592303639102925966120033852906063764224712006789325573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359071616283693235943515087511922193909552086306076122704805804090169842255269665640544513594682562739776275738495550680486080585947942581025557049371201757229742924270453915647 rfl
  have hInt118 : (549581780626726840375698532163953305914150631159936356369964246170830593569044605437998565671890113664193896902022807585287592303639102925966120033852906063764224712006789325573 : Int) * 1099511627776 ≤ (937180439957 : Int) * 644776109754207041415946569562421005148334988950192555892869692328184081139583366996191110078700531064634289885234857477807623408372809248938090001345806336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285704493470513805472431482050498811238782902644116433188063888238014238884313701355646596484017968324858014146739306797321542822424866667912532951974604578770257075729546084352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) / q11EdgeS000G002082P05LogDown)) + ((q11EdgeS000G002082P05LogK : Rat) * L2.hi))) = N3.frac (937180439957) 1099511627776 := root129_rup_cert (937180439957 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G002082P05LogPositive.lo = N3.frac (937180439955) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G002082P05LogPositive.hi = N3.frac (937180439957) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937180439955 : Int) * 1099511627776 = (937180439955 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogK : Rat) * L2.lo))) = q11EdgeS000G002082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937180439957 : Int) * 1099511627776 = (937180439957 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G002082P05LogY * q11EdgeS000G002082P05LogP6) / ((1 : Rat) - (q11EdgeS000G002082P05LogY ^ 2))))) + ((q11EdgeS000G002082P05LogUp - q11EdgeS000G002082P05LogDown) / q11EdgeS000G002082P05LogDown)) + ((q11EdgeS000G002082P05LogK : Rat) * L2.hi))) = q11EdgeS000G002082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G002082P05LogValue : QI := ⟨((937180439955 : Rat) / 1099511627776), ((937180439957 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G002082P05LogValue_exact : logI q11EdgeS000G002082P05LogArgument = q11EdgeS000G002082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G002082P05LogArgument q11EdgeS000G002082P05LogK q11EdgeS000G002082P05LogPositive q11EdgeS000G002082P05LogValue q11EdgeS000G002082P05LogK_exact q11EdgeS000G002082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05LogArgument = N3.frac (916091287605015213250094749039254450335129) (390627872444249707729074141085966506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390627872444249707729074141085966506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390627872444249707729074141085966506249999 rfl
  have hInt7 : (0 : Int) * 390627872444249707729074141085966506250000 < (916091287605015213250094749039254450335129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916091287605015213250094749039254450335128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G002082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P05LogPositive.lo = N3.frac (937180439955) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G002082P05LogPositive.hi = N3.frac (937180439957) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G002082P05LogValue.lo = N3.frac (937180439955) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G002082P05LogValue.hi = N3.frac (937180439957) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (937180439955 : Int) * 1099511627776 = (937180439955 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G002082P05LogPositive.lo = q11EdgeS000G002082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (937180439957 : Int) * 1099511627776 = (937180439957 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G002082P05LogPositive.hi = q11EdgeS000G002082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G002082P05AtanMagnitude : Rat := ((957122644140455079877 : Rat) / 2744390387500000000)
def q11EdgeS000G002082P05AtanReduced : Rat := ((2744390387500000000 : Rat) / 957122644140455079877)
def q11EdgeS000G002082P05AtanRatio : Rat := ((2744390387500000000 : Rat) / 957122644140455079877)
def q11EdgeS000G002082P05AtanDown : Rat := ((1576333587 : Rat) / 549755813888)
def q11EdgeS000G002082P05AtanUp : Rat := ((3152667175 : Rat) / 1099511627776)
def q11EdgeS000G002082P05AtanIndex : Nat := 0
theorem q11EdgeS000G002082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G002082P05AtanArgument = q11EdgeS000G002082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G002082P05AtanArgument = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt5 : (0 : Int) * 2744390387500000000 ≤ (957122644140455079877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957122644140455079877 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G002082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G002082P05AtanMagnitude = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hInt8 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957122644140455079877 : Int) * 2744390387500000000 = (957122644140455079877 : Int) * 2744390387500000000 := rfl
  have hBridge11 : q11EdgeS000G002082P05AtanArgument = q11EdgeS000G002082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G002082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G002082P05AtanMagnitude = q11EdgeS000G002082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G002082P05AtanMagnitude = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt5 : (1 : Int) * 2744390387500000000 < (957122644140455079877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954378253752955079876 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2744390387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2744390387500000000 * (957122644140455079877 : Int) = (2744390387500000000 : Int) * 1 * (957122644140455079877 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G002082P05AtanMagnitude) = N3.frac (2744390387500000000) (957122644140455079877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G002082P05AtanReduced = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hInt14 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2744390387500000000 : Int) * 957122644140455079877 = (2744390387500000000 : Int) * 957122644140455079877 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G002082P05AtanMagnitude) = q11EdgeS000G002082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G002082P05AtanIndex_exact : atIdx q11EdgeS000G002082P05AtanReduced = q11EdgeS000G002082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G002082P05AtanReduced = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (957122644140455079877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957122644140455079876 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2744390387500000000 : Int) * 8 < (1 : Int) * 957122644140455079877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935167521040455079876 rfl
  have hBridge13 : q11EdgeS000G002082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G002082P05AtanIndex]
theorem q11EdgeS000G002082P05AtanRatio_exact : (q11EdgeS000G002082P05AtanReduced - (q11EdgeS000G002082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G002082P05AtanReduced * ((q11EdgeS000G002082P05AtanIndex : Rat) / 4)) = q11EdgeS000G002082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G002082P05AtanReduced = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G002082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G002082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G002082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2744390387500000000 : Int) * 1 - (0 : Int) * 957122644140455079877) * (957122644140455079877 : Int) = (2744390387500000000 : Int) * 957122644140455079877 * 1 := rfl
  have hBridge16 : (q11EdgeS000G002082P05AtanReduced - ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2744390387500000000) (957122644140455079877) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2744390387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 957122644140455079877 * 1 := rfl
  have hBridge22 : (q11EdgeS000G002082P05AtanReduced * ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G002082P05AtanReduced * ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2744390387500000000 : Int) * 1 * (957122644140455079877 : Int) = (2744390387500000000 : Int) * 957122644140455079877 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P05AtanReduced - ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P05AtanReduced * ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2744390387500000000) (957122644140455079877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G002082P05AtanRatio = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hInt35 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (957122644140455079877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2744390387500000000 : Int) * 957122644140455079877 = (2744390387500000000 : Int) * 957122644140455079877 := rfl
  have hBridge38 : ((q11EdgeS000G002082P05AtanReduced - ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G002082P05AtanReduced * ((q11EdgeS000G002082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G002082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G002082P05AtanDown_exact : rdn q11EdgeS000G002082P05AtanRatio = q11EdgeS000G002082P05AtanDown := by
  have hBridge1 : q11EdgeS000G002082P05AtanRatio = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hInt2 : 0 < (957122644140455079877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3152667174 : Int) * 957122644140455079877 ≤ (2744390387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539236227450234142402 rfl
  have hInt4 : (2744390387500000000 : Int) * 1099511627776 < ((3152667174 : Int)+1) * 957122644140455079877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417886416690220937474 rfl
  have hBridge5 : (rdn q11EdgeS000G002082P05AtanRatio) = N3.frac (3152667174) 1099511627776 := root129_rdn_cert (3152667174 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3152667174 : Int) * 549755813888 = (1576333587 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G002082P05AtanRatio) = q11EdgeS000G002082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G002082P05AtanUp_exact : rup q11EdgeS000G002082P05AtanRatio = q11EdgeS000G002082P05AtanUp := by
  have hBridge1 : q11EdgeS000G002082P05AtanRatio = N3.frac (2744390387500000000) (957122644140455079877) := rfl
  have hInt2 : 0 < (957122644140455079877 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3152667175 : Int)-1) * 957122644140455079877 < (2744390387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539236227450234142401 rfl
  have hInt4 : (2744390387500000000 : Int) * 1099511627776 ≤ (3152667175 : Int) * 957122644140455079877 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417886416690220937475 rfl
  have hBridge5 : (rup q11EdgeS000G002082P05AtanRatio) = N3.frac (3152667175) 1099511627776 := root129_rup_cert (3152667175 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G002082P05AtanUp = N3.frac (3152667175) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3152667175 : Int) * 1099511627776 = (3152667175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G002082P05AtanRatio) = q11EdgeS000G002082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G002082P05AtanH0 : Rat := ((970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G002082P05AtanH1 : Rat := ((3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G002082P05AtanH2 : Rat := ((2125725391336538004796335954223314661796976021203587034400423766371349493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G002082P05AtanH3 : Rat := ((1004775950545421565504465295101904785106919677815 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G002082P05AtanH4 : Rat := ((3324523640492032691862863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G002082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G002082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G002082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G002082P05AtanP1 : Rat := ((2484827577504286569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G002082P05AtanP2 : Rat := ((6174368089925821275978131569673791761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G002082P05AtanP3 : Rat := ((15342240103510147490735564849029948750189573993375158009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G002082P05AtanP4 : Rat := ((38122821309894234606890420686328455637362053270099546296186401355191481121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G002082P05AtanP5 : Rat := ((94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G002082P05AtanP6 : Rat := ((235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G002082P05AtanH6_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 6 0 = q11EdgeS000G002082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G002082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G002082P05AtanH5_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 5 1 = q11EdgeS000G002082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2484827577504286569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH6)) = q11EdgeS000G002082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 5 0 q11EdgeS000G002082P05AtanH6 q11EdgeS000G002082P05AtanH5 q11EdgeS000G002082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d1273e37101cfca : q11EdgeS000G002082P05AtanH4 = N3.frac (3324523640492032691862863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanH4_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 4 2 = q11EdgeS000G002082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH4 = N3.frac (3324523640492032691862863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d1273e37101cfca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2484827577504286569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2484827577504286569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH5) = N3.frac (-2484827577504286569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2484827577504286569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324523640492032691862863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH5)) = N3.frac (3324523640492032691862863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324523640492032691862863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324523640492032691862863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH5)) = q11EdgeS000G002082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 4 1 q11EdgeS000G002082P05AtanH5 q11EdgeS000G002082P05AtanH4 q11EdgeS000G002082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2443c50bf8320a92 : q11EdgeS000G002082P05AtanH3 = N3.frac (1004775950545421565504465295101904785106919677815) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanH3_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 3 3 = q11EdgeS000G002082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH3 = N3.frac (1004775950545421565504465295101904785106919677815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2443c50bf8320a92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH4 = N3.frac (3324523640492032691862863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2d1273e37101cfca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2484827577504286569 : Int) * (3324523640492032691862863 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-917874224884394366861055791398700933420783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH4) = N3.frac (-917874224884394366861055791398700933420783) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-917874224884394366861055791398700933420783 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004775950545421565504465295101904785106919677815 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH4)) = N3.frac (1004775950545421565504465295101904785106919677815) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004775950545421565504465295101904785106919677815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004775950545421565504465295101904785106919677815 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH4)) = q11EdgeS000G002082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 3 2 q11EdgeS000G002082P05AtanH4 q11EdgeS000G002082P05AtanH3 q11EdgeS000G002082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1d8fd966e9f6f75 : q11EdgeS000G002082P05AtanH2 = N3.frac (2125725391336538004796335954223314661796976021203587034400423766371349493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanH2_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 2 4 = q11EdgeS000G002082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH2 = N3.frac (2125725391336538004796335954223314661796976021203587034400423766371349493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b1d8fd966e9f6f75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH3 = N3.frac (1004775950545421565504465295101904785106919677815) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2443c50bf8320a92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2484827577504286569 : Int) * (1004775950545421565504465295101904785106919677815 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2496694991128346713770271601835511593108444978404917926738911766735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH3) = N3.frac (-2496694991128346713770271601835511593108444978404917926738911766735) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2496694991128346713770271601835511593108444978404917926738911766735 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125725391336538004796335954223314661796976021203587034400423766371349493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH3)) = N3.frac (2125725391336538004796335954223314661796976021203587034400423766371349493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125725391336538004796335954223314661796976021203587034400423766371349493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125725391336538004796335954223314661796976021203587034400423766371349493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH3)) = q11EdgeS000G002082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 2 3 q11EdgeS000G002082P05AtanH3 q11EdgeS000G002082P05AtanH2 q11EdgeS000G002082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ac07eb1273c21e3 : q11EdgeS000G002082P05AtanH1 = N3.frac (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanH1_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 1 5 = q11EdgeS000G002082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH1 = N3.frac (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ac07eb1273c21e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH2 = N3.frac (2125725391336538004796335954223314661796976021203587034400423766371349493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b1d8fd966e9f6f75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2484827577504286569 : Int) * (2125725391336538004796335954223314661796976021203587034400423766371349493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5282061074594121286259778922387551690108170803299402206705848791236409116200833876724859517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH2) = N3.frac (-5282061074594121286259778922387551690108170803299402206705848791236409116200833876724859517) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5282061074594121286259778922387551690108170803299402206705848791236409116200833876724859517 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH2)) = N3.frac (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH2)) = q11EdgeS000G002082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 1 4 q11EdgeS000G002082P05AtanH2 q11EdgeS000G002082P05AtanH1 q11EdgeS000G002082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0bec469d525581ac : q11EdgeS000G002082P05AtanH0 = N3.frac (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanH0_exact : hsum (-q11EdgeS000G002082P05AtanDown ^ 2) 0 6 = q11EdgeS000G002082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge8 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (-2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G002082P05AtanH0 = N3.frac (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bec469d525581ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G002082P05AtanH1 = N3.frac (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0ac07eb1273c21e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2484827577504286569 : Int) * (3212308407057207396238029333457285822196653273563024931596547925467511425247442849681340151478409 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2660677505768204779981785282826630627485298115528207906725785723740031950865166366408664200466764590531993384062907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH1) = N3.frac (-2660677505768204779981785282826630627485298115528207906725785723740031950865166366408664200466764590531993384062907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2660677505768204779981785282826630627485298115528207906725785723740031950865166366408664200466764590531993384062907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH1)) = N3.frac (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G002082P05AtanDown ^ 2)) * q11EdgeS000G002082P05AtanH1)) = q11EdgeS000G002082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G002082P05AtanDown ^ 2) 0 5 q11EdgeS000G002082P05AtanH1 q11EdgeS000G002082P05AtanH0 q11EdgeS000G002082P05AtanH1_exact hBridge33
theorem q11EdgeS000G002082P05AtanP0_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G002082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G002082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ee9d6613e1c5652 : q11EdgeS000G002082P05AtanP1 = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP1_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G002082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP1 = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ee9d6613e1c5652
  have hBridge2 : q11EdgeS000G002082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP0 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2484827577504286569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2484827577504286569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP0 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 0 q11EdgeS000G002082P05AtanP0 q11EdgeS000G002082P05AtanP1 q11EdgeS000G002082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_418bc933d1c9dc29 : q11EdgeS000G002082P05AtanP2 = N3.frac (6174368089925821275978131569673791761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP2_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G002082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP2 = N3.frac (6174368089925821275978131569673791761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_418bc933d1c9dc29
  have hBridge2 : q11EdgeS000G002082P05AtanP1 = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1ee9d6613e1c5652
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2484827577504286569 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6174368089925821275978131569673791761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP1 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (6174368089925821275978131569673791761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6174368089925821275978131569673791761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6174368089925821275978131569673791761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP1 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 1 q11EdgeS000G002082P05AtanP1 q11EdgeS000G002082P05AtanP2 q11EdgeS000G002082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8a487bbe3e121ec : q11EdgeS000G002082P05AtanP3 = N3.frac (15342240103510147490735564849029948750189573993375158009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP3_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G002082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP3 = N3.frac (15342240103510147490735564849029948750189573993375158009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8a487bbe3e121ec
  have hBridge2 : q11EdgeS000G002082P05AtanP2 = N3.frac (6174368089925821275978131569673791761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_418bc933d1c9dc29
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6174368089925821275978131569673791761 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15342240103510147490735564849029948750189573993375158009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP2 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (15342240103510147490735564849029948750189573993375158009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15342240103510147490735564849029948750189573993375158009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15342240103510147490735564849029948750189573993375158009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP2 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 2 q11EdgeS000G002082P05AtanP2 q11EdgeS000G002082P05AtanP3 q11EdgeS000G002082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d8f68c11c2f9f0c : q11EdgeS000G002082P05AtanP4 = N3.frac (38122821309894234606890420686328455637362053270099546296186401355191481121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP4_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G002082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP4 = N3.frac (38122821309894234606890420686328455637362053270099546296186401355191481121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d8f68c11c2f9f0c
  have hBridge2 : q11EdgeS000G002082P05AtanP3 = N3.frac (15342240103510147490735564849029948750189573993375158009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b8a487bbe3e121ec
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15342240103510147490735564849029948750189573993375158009 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (38122821309894234606890420686328455637362053270099546296186401355191481121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP3 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (38122821309894234606890420686328455637362053270099546296186401355191481121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38122821309894234606890420686328455637362053270099546296186401355191481121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (38122821309894234606890420686328455637362053270099546296186401355191481121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP3 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 3 q11EdgeS000G002082P05AtanP3 q11EdgeS000G002082P05AtanP4 q11EdgeS000G002082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ffe4cf21c979c17 : q11EdgeS000G002082P05AtanP5 = N3.frac (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP5_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G002082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP5 = N3.frac (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ffe4cf21c979c17
  have hBridge2 : q11EdgeS000G002082P05AtanP4 = N3.frac (38122821309894234606890420686328455637362053270099546296186401355191481121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5d8f68c11c2f9f0c
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38122821309894234606890420686328455637362053270099546296186401355191481121 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP4 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP4 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 4 q11EdgeS000G002082P05AtanP4 q11EdgeS000G002082P05AtanP5 q11EdgeS000G002082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a62169f9405e24b2 : q11EdgeS000G002082P05AtanP6 = N3.frac (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanP6_exact : (q11EdgeS000G002082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G002082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G002082P05AtanP6 = N3.frac (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a62169f9405e24b2
  have hBridge2 : q11EdgeS000G002082P05AtanP5 = N3.frac (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ffe4cf21c979c17
  have hBridge3 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1576333587 : Int) * (1576333587 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2484827577504286569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G002082P05AtanDown ^ 2) = (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanDown) := pow_two q11EdgeS000G002082P05AtanDown
  have hBridge10 : (q11EdgeS000G002082P05AtanDown ^ 2) = N3.frac (2484827577504286569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94728637723093283863475720861310047454413543599320400226325910509930462528802136169537363849 : Int) * (2484827577504286569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G002082P05AtanP5 * (q11EdgeS000G002082P05AtanDown ^ 2)) = N3.frac (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G002082P05AtanP5 * (q11EdgeS000G002082P05AtanDown ^ 2)) = q11EdgeS000G002082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G002082P05AtanDown ^ 2) 5 q11EdgeS000G002082P05AtanP5 q11EdgeS000G002082P05AtanP6 q11EdgeS000G002082P05AtanP5_exact hBridge19
def q11EdgeS000G002082P05AtanSeries : QI := ⟨((6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Rat) / (5005 * 2 ^ 507)), ((6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G002082P05AtanShifted : QI := ⟨((6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Rat) / (5005 * 2 ^ 507)), ((6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G002082P05AtanPositive : QI := ⟨((62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G002082P05AtanValue : QI := ⟨((1723956167643 : Rat) / 1099511627776), ((1723956167645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bf65dc7c46357912 : q11EdgeS000G002082P05AtanSeries.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a664026dd0838450 : q11EdgeS000G002082P05AtanSeries.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanSeries_exact : atser q11EdgeS000G002082P05AtanRatio = q11EdgeS000G002082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G002082P05AtanRatio q11EdgeS000G002082P05AtanDown q11EdgeS000G002082P05AtanUp q11EdgeS000G002082P05AtanH0 q11EdgeS000G002082P05AtanP6 q11EdgeS000G002082P05AtanSeries
    q11EdgeS000G002082P05AtanDown_exact q11EdgeS000G002082P05AtanUp_exact q11EdgeS000G002082P05AtanH0_exact q11EdgeS000G002082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05AtanDown = N3.frac (1576333587) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G002082P05AtanUp = N3.frac (3152667175) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G002082P05AtanH0 = N3.frac (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0bec469d525581ac
  have hBridge7 : q11EdgeS000G002082P05AtanP6 = N3.frac (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a62169f9405e24b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1576333587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1576333587 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G002082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1576333587 : Int) * (970862772001654199585775566282255817526537290326153077690339223694890844417740404298881111856163854624884781687775883333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (1530403595874130734366659512574664567293223994549085280866702103733762678354475657943285483138774997020591167379603672226401405471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) = N3.frac (1530403595874130734366659512574664567293223994549085280866702103733762678354475657943285483138774997020591167379603672226401405471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1576333587 : Int) * (235384331393755061190876258452592633949857192173896558749884859186550062530786578107808281952684863405716844081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) = N3.frac (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat)) = N3.frac (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1530403595874130734366659512574664567293223994549085280866702103733762678354475657943285483138774997020591167379603672226401405471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) - ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat))) = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1530403595874130734366659512574664567293223994549085280866702103733762678354475657943285483138774997020591167379603672226401405471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (371044227429514625006418464159714416123956365877226690221162235918524362224229104600137101798783095012938669136522448547 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (6012969369820754958684490697577272482371231256994807978823245562133034623440770978908179586269404424258923485770854219251011864820715416516368473200329507 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) + ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat))) = N3.frac (6012969369820754958684490697577272482371231256994807978823245562133034623440770978908179586269404424258923485770854219251011864820715416516368473200329507) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3152667175 : Int) * 549755813888 - (1576333587 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G002082P05AtanUp - q11EdgeS000G002082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((6012969369820754958684490697577272482371231256994807978823245562133034623440770978908179586269404424258923485770854219251011864820715416516368473200329507 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) + ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P05AtanUp - q11EdgeS000G002082P05AtanDown)) = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G002082P05AtanSeries.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf65dc7c46357912
  have hBridge52 : q11EdgeS000G002082P05AtanSeries.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a664026dd0838450
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) - ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat))) = q11EdgeS000G002082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanH0) + ((q11EdgeS000G002082P05AtanDown * q11EdgeS000G002082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G002082P05AtanUp - q11EdgeS000G002082P05AtanDown)) = q11EdgeS000G002082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_12c6e56b16d481d9 : q11EdgeS000G002082P05AtanShifted.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6d39d2c6262310c : q11EdgeS000G002082P05AtanShifted.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanShifted_exact : atanS q11EdgeS000G002082P05AtanReduced = q11EdgeS000G002082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G002082P05AtanReduced q11EdgeS000G002082P05AtanRatio q11EdgeS000G002082P05AtanIndex q11EdgeS000G002082P05AtanSeries q11EdgeS000G002082P05AtanShifted
    q11EdgeS000G002082P05AtanIndex_exact q11EdgeS000G002082P05AtanRatio_exact q11EdgeS000G002082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05AtanSeries.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bf65dc7c46357912
  have hBridge5 : q11EdgeS000G002082P05AtanSeries.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a664026dd0838450
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G002082P05AtanSeries.lo) = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G002082P05AtanSeries.hi) = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G002082P05AtanShifted.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c6e56b16d481d9
  have hBridge17 : q11EdgeS000G002082P05AtanShifted.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6d39d2c6262310c
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G002082P05AtanSeries.lo) = q11EdgeS000G002082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G002082P05AtanSeries.hi) = q11EdgeS000G002082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G002082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fadcdd39d8e1cc6c : q11EdgeS000G002082P05AtanPositive.lo = N3.frac (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30a280f2eaefa0d3 : q11EdgeS000G002082P05AtanPositive.hi = N3.frac (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G002082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G002082P05AtanPositive_exact : atanP q11EdgeS000G002082P05AtanMagnitude = q11EdgeS000G002082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G002082P05AtanMagnitude q11EdgeS000G002082P05AtanReduced q11EdgeS000G002082P05AtanShifted q11EdgeS000G002082P05AtanPositive
    q11EdgeS000G002082P05AtanReduced_exact q11EdgeS000G002082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05AtanMagnitude = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt7 : (1 : Int) * 2744390387500000000 < (957122644140455079877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954378253752955079876 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G002082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G002082P05AtanShifted.lo = N3.frac (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12c6e56b16d481d9
  have hBridge24 : q11EdgeS000G002082P05AtanShifted.hi = N3.frac (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6d39d2c6262310c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (6012969371728024428207383900466053504724111794137353596991968781133288600848606129395597424245738902509994935435763129195181804712282447555777392628794147 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P05AtanShifted.hi) = N3.frac (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (6012969369820754958684490697576986778316110530733553036605842582032619177039045514356709291347747160500010829360312113682626801837555453741133350914948317 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P05AtanShifted.lo) = N3.frac (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G002082P05AtanPositive.lo = N3.frac (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fadcdd39d8e1cc6c
  have hBridge46 : q11EdgeS000G002082P05AtanPositive.hi = N3.frac (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a280f2eaefa0d3
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G002082P05AtanShifted.hi) = q11EdgeS000G002082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G002082P05AtanShifted.lo) = q11EdgeS000G002082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G002082P05AtanValue_exact : atanI q11EdgeS000G002082P05AtanArgument = q11EdgeS000G002082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G002082P05AtanArgument q11EdgeS000G002082P05AtanMagnitude q11EdgeS000G002082P05AtanPositive q11EdgeS000G002082P05AtanValue
    q11EdgeS000G002082P05AtanMagnitude_exact q11EdgeS000G002082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05AtanArgument = N3.frac (957122644140455079877) (2744390387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2744390387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2744390387499999999 rfl
  have hInt7 : (0 : Int) * 2744390387500000000 ≤ (957122644140455079877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957122644140455079877 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G002082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G002082P05AtanPositive.lo = N3.frac (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fadcdd39d8e1cc6c
  have hBridge10 : q11EdgeS000G002082P05AtanPositive.hi = N3.frac (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a280f2eaefa0d3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723956167643 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30811513678338535814030652093085226962144164115481584938978684075828821244808687133540941123452699699390858160647362151415467367667292389662469799655091749133473697234944 rfl
  have hInt13 : (62714556986668658469542468152710629660981828892359478869381869971192148759521443388566875958416502549447708941265381903504979365764292695984503071252966946878773789420969 : Int) * 1099511627776 < ((1723956167643 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9186826147150209448215476892808654280151474166856157422749522216459141770341205803936516913879210228685772342424996626419328455116292552309964967397708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G002082P05AtanPositive.lo) = N3.frac (1723956167643) 1099511627776 := root129_rdn_cert (1723956167643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723956167645 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30811513898231734463340334131691518771521784896867247418404507492074988383790456703490093525107842061225382443449616313959981034852482780979710667968263023354471207927807 rfl
  have hInt17 : (62714556986705036747893454976710072493250243399277088392483037154133314961255651295772923472560283167661592815506520117839434383416272665262292544936927402220655006224983 : Int) * 1099511627776 ≤ (1723956167645 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9186825927257010798905794854202362470773853385470494943323698800212974631359436233987364512224067866851248059622742463874814787931102160992724099084536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G002082P05AtanPositive.hi) = N3.frac (1723956167645) 1099511627776 := root129_rup_cert (1723956167645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G002082P05AtanValue.lo = N3.frac (1723956167643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G002082P05AtanValue.hi = N3.frac (1723956167645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723956167643 : Int) * 1099511627776 = (1723956167643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G002082P05AtanPositive.lo) = q11EdgeS000G002082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723956167645 : Int) * 1099511627776 = (1723956167645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G002082P05AtanPositive.hi) = q11EdgeS000G002082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G002082P05 : EV := ⟨⟨((-958617207179 : Rat) / 1099511627776), ((-119827150897 : Rat) / 137438953472)⟩, ⟨((937180439955 : Rat) / 2199023255552), ((937180439957 : Rat) / 2199023255552)⟩, ⟨((1723956167643 : Rat) / 1099511627776), ((1723956167645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G002082P05AtU_exact : edge q11EdgeS000G002082P05U q11EdgeS000G002082Y = q11EdgeS000G002082P05 := by
  refine q11Edge082_exact q11EdgeS000G002082P05U q11EdgeS000G002082Y q11EdgeS000G002082P05LogArgument q11EdgeS000G002082P05AtanArgument q11EdgeS000G002082P05LogValue q11EdgeS000G002082P05AtanValue q11EdgeS000G002082P05
    q11EdgeS000G002082P05LogArgument_exact q11EdgeS000G002082P05AtanArgument_exact q11EdgeS000G002082P05LogValue_exact q11EdgeS000G002082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G002082P05U = N3.frac (957122644140455079877) (625002297951175302500) := rfl
  have hBridge5 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := rfl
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
  have hInt17 : 0 < (625002297951175302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625002297951175302499 rfl
  have hInt18 : (0 : Int) * 625002297951175302500 ≤ (957122644140455079877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 957122644140455079877 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G002082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000919180470121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000919180470120 rfl
  have hInt22 : (0 : Int) * 250000919180470121 ≤ (1097756155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1097756155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G002082P05LogValue.lo = N3.frac (937180439955) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G002082P05LogValue.hi = N3.frac (937180439957) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (937180439955 : Int) * (2199023255552 : Int) = (937180439955 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) = N3.frac (937180439955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (937180439957 : Int) * (2199023255552 : Int) = (937180439957 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) = N3.frac (937180439957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G002082P05AtanValue.lo = N3.frac (1723956167643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G002082P05AtanValue.hi = N3.frac (1723956167645) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((937180439955 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261842815597 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1261842815597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (957122644140455079877 : Int) * (-1261842815597 : Int) * (1374394587968074613248208404480000 : Int) = (-1207738332153837311924895216441569 : Int) * 625002297951175302500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1207738332153837311924895216441569) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1097756155000000 : Int) * (1723956167643 : Int) * (4294983087400233166400651264 : Int) = (29570054593442423322890625 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.lo) = N3.frac (29570054593442423322890625) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374394587968074613248208404480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1207738332153837311924895216441569 : Int) * 4294983087400233166400651264 + (29570054593442423322890625 : Int) * 1374394587968074613248208404480000) * (1374394587968074613248208404480000 : Int) = (-1198275914683935736461570216441569 : Int) * 1374394587968074613248208404480000 * 4294983087400233166400651264 := rfl
  have hBridge57 : ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.lo)) = N3.frac (-1198275914683935736461570216441569) (1374394587968074613248208404480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((937180439957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1261842815595 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1261842815595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625002297951175302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (957122644140455079877 : Int) * (-1261842815595 : Int) * (274878917593614922649641680896000 : Int) = (-241547666430384613327322861256363 : Int) * 625002297951175302500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) - (1 : Rat))) = N3.frac (-241547666430384613327322861256363) (274878917593614922649641680896000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000919180470121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1097756155000000 : Int) * (1723956167645 : Int) * (4294983087400233166400651264 : Int) = (29570054593476728202734375 : Int) * 250000919180470121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.hi) = N3.frac (29570054593476728202734375) (4294983087400233166400651264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294983087400233166400651264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274878917593614922649641680896000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-241547666430384613327322861256363 : Int) * 4294983087400233166400651264 + (29570054593476728202734375 : Int) * 274878917593614922649641680896000) * (274878917593614922649641680896000 : Int) = (-239655182936402102722347861256363 : Int) * 274878917593614922649641680896000 * 4294983087400233166400651264 := rfl
  have hBridge77 : ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.hi)) = N3.frac (-239655182936402102722347861256363) (274878917593614922649641680896000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374394587968074613248208404480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-958617207179 : Int) * 1374394587968074613248208404480000 ≤ (-1198275914683935736461570216441569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978640010849671079383022180499456 rfl
  have hInt80 : (-1198275914683935736461570216441569 : Int) * 1099511627776 < ((-958617207179 : Int)+1) * 1374394587968074613248208404480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395754577118403533865186223980543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.lo))) = N3.frac (-958617207179) 1099511627776 := root129_rdn_cert (-958617207179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274878917593614922649641680896000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-958617207176 : Int)-1) * 274878917593614922649641680896000 < (-239655182936402102722347861256363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69331148872531097799468423053311 rfl
  have hInt84 : (-239655182936402102722347861256363 : Int) * 1099511627776 ≤ (-958617207176 : Int) * 274878917593614922649641680896000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205547768721083824850173257842688 rfl
  have hBridge85 : (rup ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.hi))) = N3.frac (-958617207176) 1099511627776 := root129_rup_cert (-958617207176 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G002082P05.g.lo = N3.frac (-958617207179) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-958617207179 : Int) * 1099511627776 = (-958617207179 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.lo))) = q11EdgeS000G002082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G002082P05.g.hi = N3.frac (-119827150897) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-958617207176 : Int) * 137438953472 = (-119827150897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G002082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G002082Y * q11EdgeS000G002082P05AtanValue.hi))) = q11EdgeS000G002082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G002082P05.l.lo = N3.frac (937180439955) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (937180439955 : Int) * 2199023255552 = (937180439955 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.lo) = q11EdgeS000G002082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G002082P05.l.hi = N3.frac (937180439957) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (937180439957 : Int) * 2199023255552 = (937180439957 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G002082P05LogValue.hi) = q11EdgeS000G002082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G002082P05.a.lo = N3.frac (1723956167643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723956167643 : Int) * 1099511627776 = (1723956167643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G002082P05AtanValue.lo = q11EdgeS000G002082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G002082P05.a.hi = N3.frac (1723956167645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723956167645 : Int) * 1099511627776 = (1723956167645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G002082P05AtanValue.hi = q11EdgeS000G002082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G002082P05_exact : edge (q11EdgeS000G002082X - pinnedEdge 5) q11EdgeS000G002082Y = q11EdgeS000G002082P05 := by
  rw [q11EdgeS000G002082P05U_exact]
  exact q11EdgeS000G002082P05AtU_exact

end Li2Lean.P0.Q11Data
end
