/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082E0U : Rat := ((11918199406461748783289 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082E0LogArgument : Rat := ((161909711864952930837648076991536871885657521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082E0AtanArgument : Rat := ((11918199406461748783289 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082E0U_exact : q11EdgeS004G020082X = q11EdgeS004G020082E0U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082E0U = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11918199406461748783289 : Int) * 5757660409708729805000 = (11918199406461748783289 : Int) * 5757660409708729805000 := rfl
  have hBridge6 : q11EdgeS004G020082X = q11EdgeS004G020082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G020082E0LogArgument_exact : q11EdgeS004G020082E0U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082E0LogArgument := by
  have hBridge1 : q11EdgeS004G020082E0U = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11918199406461748783289 : Int) * (11918199406461748783289 : Int) * (33150653393527298359355878426495338025000000 : Int) = (142043477092185180985645576991536871885657521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082E0U * q11EdgeS004G020082E0U) = N3.frac (142043477092185180985645576991536871885657521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0U ^ 2) = (q11EdgeS004G020082E0U * q11EdgeS004G020082E0U) := pow_two q11EdgeS004G020082E0U
  have hBridge8 : (q11EdgeS004G020082E0U ^ 2) = N3.frac (142043477092185180985645576991536871885657521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((142043477092185180985645576991536871885657521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082E0U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082E0LogArgument = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 = (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082E0U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082E0AtanArgument_exact : q11EdgeS004G020082E0U / q11EdgeS004G020082Y = q11EdgeS004G020082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G020082E0U = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11918199406461748783289 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (11918199406461748783289 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082E0U / q11EdgeS004G020082Y) = N3.frac (11918199406461748783289) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082E0AtanArgument = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11918199406461748783289 : Int) * 4457155457550000000000 = (11918199406461748783289 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082E0U / q11EdgeS004G020082Y) = q11EdgeS004G020082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082E0LogK : Int := 2
def q11EdgeS004G020082E0LogDown : Rat := ((335629905865 : Rat) / 274877906944)
def q11EdgeS004G020082E0LogUp : Rat := ((1342519623461 : Rat) / 1099511627776)
def q11EdgeS004G020082E0LogY : Rat := ((60751998921 : Rat) / 610507812809)
theorem q11EdgeS004G020082E0LogK_exact : logRed q11EdgeS004G020082E0LogArgument = q11EdgeS004G020082E0LogK := by
  have hBridge1 : q11EdgeS004G020082E0LogArgument = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2745490220516422396565853127311541521155119 : Int) * 161909711864952930837648076991536871885657521 + (13409133305911048889083770543002211877956830 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082E0LogArgument.num = (161909711864952930837648076991536871885657521 : Int) ∧ q11EdgeS004G020082E0LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-2745490220516422396565853127311541521155119) (13409133305911048889083770543002211877956830) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 161909711864952930837648076991536871885657521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (161909711864952930837648076991536871885657521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 161909711864952930837648076991536871885657521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161909711864952930837648076991536871885657521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082E0LogArgument / pow2z (2 : Int)) = N3.frac (161909711864952930837648076991536871885657521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (132602613574109193437423513705981352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132602613574109193437423513705981352099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (161909711864952930837648076991536871885657521 : Int) * 3 ≤ (4 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44681318701577981236749823849314792743027437 rfl
  have hBridge42 : (q11EdgeS004G020082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (132602613574109193437423513705981352100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132602613574109193437423513705981352099999999 rfl
  have hInt45 : (2 : Int) * 132602613574109193437423513705981352100000000 ≤ (161909711864952930837648076991536871885657521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220523908446640405638097203562647911456972563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G020082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 161909711864952930837648076991536871885657521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G020082E0LogDown_exact : rdn (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK) = q11EdgeS004G020082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G020082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogArgument = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161909711864952930837648076991536871885657521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK) = N3.frac (161909711864952930837648076991536871885657521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1342519623460 : Int) * 132602613574109193437423513705981352100000000 ≤ (161909711864952930837648076991536871885657521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52578492390265623296645011848791196766903296 rfl
  have hInt18 : (161909711864952930837648076991536871885657521 : Int) * 1099511627776 < ((1342519623460 : Int)+1) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80024121183843570140778501857190155333096703 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK)) = N3.frac (1342519623460) 1099511627776 := root129_rdn_cert (1342519623460 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082E0LogDown = N3.frac (335629905865) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1342519623460 : Int) * 274877906944 = (335629905865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK)) = q11EdgeS004G020082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082E0LogUp_exact : rup (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK) = q11EdgeS004G020082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G020082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G020082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogArgument = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := rfl
  have hInt10 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (132602613574109193437423513705981352100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161909711864952930837648076991536871885657521 : Int) * 1 * (132602613574109193437423513705981352100000000 : Int) = (161909711864952930837648076991536871885657521 : Int) * 33150653393527298359355878426495338025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK) = N3.frac (161909711864952930837648076991536871885657521) (132602613574109193437423513705981352100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (132602613574109193437423513705981352100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1342519623461 : Int)-1) * 132602613574109193437423513705981352100000000 < (161909711864952930837648076991536871885657521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52578492390265623296645011848791196766903295 rfl
  have hInt18 : (161909711864952930837648076991536871885657521 : Int) * 1099511627776 ≤ (1342519623461 : Int) * 132602613574109193437423513705981352100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80024121183843570140778501857190155333096704 rfl
  have hBridge19 : (rup (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK)) = N3.frac (1342519623461) 1099511627776 := root129_rup_cert (1342519623461 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082E0LogUp = N3.frac (1342519623461) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1342519623461 : Int) * 1099511627776 = (1342519623461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082E0LogArgument / pow2z q11EdgeS004G020082E0LogK)) = q11EdgeS004G020082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082E0LogY_exact : logCoordinate q11EdgeS004G020082E0LogDown = q11EdgeS004G020082E0LogY := by
  have hBridge1 : q11EdgeS004G020082E0LogDown = N3.frac (335629905865) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((335629905865 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (60751998921 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082E0LogDown - (1 : Rat)) = N3.frac (60751998921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((335629905865 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (610507812809 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082E0LogDown + (1 : Rat)) = N3.frac (610507812809) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60751998921 : Int) * 274877906944 * (610507812809 : Int) = (60751998921 : Int) * 274877906944 * (610507812809 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082E0LogDown - (1 : Rat)) / (q11EdgeS004G020082E0LogDown + (1 : Rat))) = N3.frac (60751998921) (610507812809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082E0LogDown = ((q11EdgeS004G020082E0LogDown - (1 : Rat)) / (q11EdgeS004G020082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082E0LogDown = N3.frac (60751998921) (610507812809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt23 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60751998921 : Int) * 610507812809 = (60751998921 : Int) * 610507812809 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082E0LogDown = q11EdgeS004G020082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082E0LogH0 : Rat := ((2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652 : Rat) / 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385)
def q11EdgeS004G020082E0LogH1 : Rat := ((7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161 : Rat) / 22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755)
def q11EdgeS004G020082E0LogH2 : Rat := ((4015344070927632461794894236402212820561713393351178753059021096318537312 : Rat) / 19934625718676031444197345609381315022997305164576662610573760680383436785)
def q11EdgeS004G020082E0LogH3 : Rat := ((1539985142598731095591859494462984340971124025751 : Rat) / 10696843194386754642519865797271849997124948594797)
def q11EdgeS004G020082E0LogH4 : Rat := ((4133134932865193495653460 : Rat) / 36899259160582069462577619)
def q11EdgeS004G020082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082E0LogP1 : Rat := ((3690805372897185164241 : Rat) / 372719789500828984470481)
def q11EdgeS004G020082E0LogP2 : Rat := ((13622044300606730032523711424238150145106081 : Rat) / 138920041485542268084673581782751298663960371361)
def q11EdgeS004G020082E0LogP3 : Rat := ((50276314294522798116530275902135668868782096030902149264352849521 : Rat) / 51778248619937744010902196388003415644148844583316006780711066702294641)
def q11EdgeS004G020082E0LogP4 : Rat := ((185560090927692296762724996975142573976020757644976186016344524114752735436074743178561 : Rat) / 19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321)
def q11EdgeS004G020082E0LogP5 : Rat := ((684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201 : Rat) / 7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401)
def q11EdgeS004G020082E0LogP6 : Rat := ((2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441 : Rat) / 2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881)
theorem q11EdgeS004G020082E0LogH6_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 6 0 = q11EdgeS004G020082E0LogH6 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082E0LogH5_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 5 1 = q11EdgeS004G020082E0LogH5 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 372719789500828984470481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH6)) = q11EdgeS004G020082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 5 0 q11EdgeS004G020082E0LogH6 q11EdgeS004G020082E0LogH5 q11EdgeS004G020082E0LogH6_exact hBridge32
theorem q11EdgeS004G020082E0LogH4_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 4 2 = q11EdgeS004G020082E0LogH4 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH4 = N3.frac (4133134932865193495653460) (36899259160582069462577619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4099917684509118829175291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (1 : Int) * (4099917684509118829175291 : Int) = (3690805372897185164241 : Int) * 372719789500828984470481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH5) = N3.frac (3690805372897185164241) (4099917684509118829175291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4099917684509118829175291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36899259160582069462577619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4099917684509118829175291 + (3690805372897185164241 : Int) * 9) * (36899259160582069462577619 : Int) = (4133134932865193495653460 : Int) * 9 * 4099917684509118829175291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH5)) = N3.frac (4133134932865193495653460) (36899259160582069462577619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36899259160582069462577619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36899259160582069462577619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4133134932865193495653460 : Int) * 36899259160582069462577619 = (4133134932865193495653460 : Int) * 36899259160582069462577619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH5)) = q11EdgeS004G020082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 4 1 q11EdgeS004G020082E0LogH5 q11EdgeS004G020082E0LogH4 q11EdgeS004G020082E0LogH5_exact hBridge32
theorem q11EdgeS004G020082E0LogH3_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 3 3 = q11EdgeS004G020082E0LogH3 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH3 = N3.frac (1539985142598731095591859494462984340971124025751) (10696843194386754642519865797271849997124948594797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH4 = N3.frac (4133134932865193495653460) (36899259160582069462577619) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36899259160582069462577619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1528120456340964948931409399610264285303564084971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (4133134932865193495653460 : Int) * (1528120456340964948931409399610264285303564084971 : Int) = (1694955179680878094350013550388579381079991540 : Int) * 372719789500828984470481 * 36899259160582069462577619 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH4) = N3.frac (1694955179680878094350013550388579381079991540) (1528120456340964948931409399610264285303564084971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1528120456340964948931409399610264285303564084971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10696843194386754642519865797271849997124948594797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1528120456340964948931409399610264285303564084971 + (1694955179680878094350013550388579381079991540 : Int) * 7) * (10696843194386754642519865797271849997124948594797 : Int) = (1539985142598731095591859494462984340971124025751 : Int) * 7 * 1528120456340964948931409399610264285303564084971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH4)) = N3.frac (1539985142598731095591859494462984340971124025751) (10696843194386754642519865797271849997124948594797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10696843194386754642519865797271849997124948594797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10696843194386754642519865797271849997124948594797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1539985142598731095591859494462984340971124025751 : Int) * 10696843194386754642519865797271849997124948594797 = (1539985142598731095591859494462984340971124025751 : Int) * 10696843194386754642519865797271849997124948594797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH4)) = q11EdgeS004G020082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 3 2 q11EdgeS004G020082E0LogH4 q11EdgeS004G020082E0LogH3 q11EdgeS004G020082E0LogH4_exact hBridge32
theorem q11EdgeS004G020082E0LogH2_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 2 4 = q11EdgeS004G020082E0LogH2 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH2 = N3.frac (4015344070927632461794894236402212820561713393351178753059021096318537312) (19934625718676031444197345609381315022997305164576662610573760680383436785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH3 = N3.frac (1539985142598731095591859494462984340971124025751) (10696843194386754642519865797271849997124948594797) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10696843194386754642519865797271849997124948594797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3986925143735206288839469121876263004599461032915332522114752136076687357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (1539985142598731095591859494462984340971124025751 : Int) * (3986925143735206288839469121876263004599461032915332522114752136076687357 : Int) = (5683785438485234591085022905189963192450472087169246188853792048369991 : Int) * 372719789500828984470481 * 10696843194386754642519865797271849997124948594797 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH3) = N3.frac (5683785438485234591085022905189963192450472087169246188853792048369991) (3986925143735206288839469121876263004599461032915332522114752136076687357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3986925143735206288839469121876263004599461032915332522114752136076687357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19934625718676031444197345609381315022997305164576662610573760680383436785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3986925143735206288839469121876263004599461032915332522114752136076687357 + (5683785438485234591085022905189963192450472087169246188853792048369991 : Int) * 5) * (19934625718676031444197345609381315022997305164576662610573760680383436785 : Int) = (4015344070927632461794894236402212820561713393351178753059021096318537312 : Int) * 5 * 3986925143735206288839469121876263004599461032915332522114752136076687357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH3)) = N3.frac (4015344070927632461794894236402212820561713393351178753059021096318537312) (19934625718676031444197345609381315022997305164576662610573760680383436785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19934625718676031444197345609381315022997305164576662610573760680383436785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19934625718676031444197345609381315022997305164576662610573760680383436785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4015344070927632461794894236402212820561713393351178753059021096318537312 : Int) * 19934625718676031444197345609381315022997305164576662610573760680383436785 = (4015344070927632461794894236402212820561713393351178753059021096318537312 : Int) * 19934625718676031444197345609381315022997305164576662610573760680383436785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH3)) = q11EdgeS004G020082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 2 3 q11EdgeS004G020082E0LogH3 q11EdgeS004G020082E0LogH2 q11EdgeS004G020082E0LogH3_exact hBridge32
theorem q11EdgeS004G020082E0LogH1_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 1 5 = q11EdgeS004G020082E0LogH1 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH1 = N3.frac (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161) (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH2 = N3.frac (4015344070927632461794894236402212820561713393351178753059021096318537312) (19934625718676031444197345609381315022997305164576662610573760680383436785) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19934625718676031444197345609381315022997305164576662610573760680383436785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (4015344070927632461794894236402212820561713393351178753059021096318537312 : Int) * (7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585 : Int) = (14819853471010562042993513893345860373958187440056376317012643242307994357779270842719606660192 : Int) * 372719789500828984470481 * 19934625718676031444197345609381315022997305164576662610573760680383436785 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH2) = N3.frac (14819853471010562042993513893345860373958187440056376317012643242307994357779270842719606660192) (7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585 + (14819853471010562042993513893345860373958187440056376317012643242307994357779270842719606660192 : Int) * 3) * (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 : Int) = (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161 : Int) * 3 * 7430029501642742153722249225986507402854801959708631416184919106228648017900977239127256162043585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH2)) = N3.frac (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161) (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161 : Int) * 22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 = (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161 : Int) * 22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH2)) = q11EdgeS004G020082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 1 4 q11EdgeS004G020082E0LogH2 q11EdgeS004G020082E0LogH1 q11EdgeS004G020082E0LogH2_exact hBridge32
theorem q11EdgeS004G020082E0LogH0_exact : hsum (q11EdgeS004G020082E0LogY ^ 2) 0 6 = q11EdgeS004G020082E0LogH0 := by
  have hBridge1 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt2 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge6 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge8 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E0LogH0 = N3.frac (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652) (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E0LogH1 = N3.frac (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161) (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755) := rfl
  have hInt19 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3690805372897185164241 : Int) * (7474489062055773839851229767666544983976676522028800545135957035955572000974315051655414982024161 : Int) * (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) = (9195628129965564049499351333639757647216836354326767543144685590095352080502436878247834990061999580725750316471742267 : Int) * 372719789500828984470481 * 22290088504928226461166747677959522208564405879125894248554757318685944053702931717381768486130755 := rfl
  have hBridge23 : ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH1) = N3.frac (9195628129965564049499351333639757647216836354326767543144685590095352080502436878247834990061999580725750316471742267) (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 + (9195628129965564049499351333639757647216836354326767543144685590095352080502436878247834990061999580725750316471742267 : Int) * 1) * (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) = (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652 : Int) * 1 * 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH1)) = N3.frac (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652) (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652 : Int) * 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 = (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652 : Int) * 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082E0LogY ^ 2) * q11EdgeS004G020082E0LogH1)) = q11EdgeS004G020082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 0 5 q11EdgeS004G020082E0LogH1 q11EdgeS004G020082E0LogH0 q11EdgeS004G020082E0LogH1_exact hBridge32
theorem q11EdgeS004G020082E0LogP0_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082E0LogP0 := by
  have hBridge1 : q11EdgeS004G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082E0LogP1_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082E0LogP1 := by
  have hBridge1 : q11EdgeS004G020082E0LogP1 = N3.frac (3690805372897185164241) (372719789500828984470481) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3690805372897185164241 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 1 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP0 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3690805372897185164241 : Int) * 372719789500828984470481 = (3690805372897185164241 : Int) * 372719789500828984470481 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP0 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 0 q11EdgeS004G020082E0LogP0 q11EdgeS004G020082E0LogP1 q11EdgeS004G020082E0LogP0_exact hBridge19
theorem q11EdgeS004G020082E0LogP2_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082E0LogP2 := by
  have hBridge1 : q11EdgeS004G020082E0LogP2 = N3.frac (13622044300606730032523711424238150145106081) (138920041485542268084673581782751298663960371361) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP1 = N3.frac (3690805372897185164241) (372719789500828984470481) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138920041485542268084673581782751298663960371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3690805372897185164241 : Int) * (3690805372897185164241 : Int) * (138920041485542268084673581782751298663960371361 : Int) = (13622044300606730032523711424238150145106081 : Int) * 372719789500828984470481 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP1 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (13622044300606730032523711424238150145106081) (138920041485542268084673581782751298663960371361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138920041485542268084673581782751298663960371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138920041485542268084673581782751298663960371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13622044300606730032523711424238150145106081 : Int) * 138920041485542268084673581782751298663960371361 = (13622044300606730032523711424238150145106081 : Int) * 138920041485542268084673581782751298663960371361 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP1 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 1 q11EdgeS004G020082E0LogP1 q11EdgeS004G020082E0LogP2 q11EdgeS004G020082E0LogP1_exact hBridge19
theorem q11EdgeS004G020082E0LogP3_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082E0LogP3 := by
  have hBridge1 : q11EdgeS004G020082E0LogP3 = N3.frac (50276314294522798116530275902135668868782096030902149264352849521) (51778248619937744010902196388003415644148844583316006780711066702294641) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP2 = N3.frac (13622044300606730032523711424238150145106081) (138920041485542268084673581782751298663960371361) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (138920041485542268084673581782751298663960371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51778248619937744010902196388003415644148844583316006780711066702294641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13622044300606730032523711424238150145106081 : Int) * (3690805372897185164241 : Int) * (51778248619937744010902196388003415644148844583316006780711066702294641 : Int) = (50276314294522798116530275902135668868782096030902149264352849521 : Int) * 138920041485542268084673581782751298663960371361 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP2 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (50276314294522798116530275902135668868782096030902149264352849521) (51778248619937744010902196388003415644148844583316006780711066702294641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51778248619937744010902196388003415644148844583316006780711066702294641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51778248619937744010902196388003415644148844583316006780711066702294641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50276314294522798116530275902135668868782096030902149264352849521 : Int) * 51778248619937744010902196388003415644148844583316006780711066702294641 = (50276314294522798116530275902135668868782096030902149264352849521 : Int) * 51778248619937744010902196388003415644148844583316006780711066702294641 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP2 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 2 q11EdgeS004G020082E0LogP2 q11EdgeS004G020082E0LogP3 q11EdgeS004G020082E0LogP2_exact hBridge19
theorem q11EdgeS004G020082E0LogP4_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082E0LogP4 := by
  have hBridge1 : q11EdgeS004G020082E0LogP4 = N3.frac (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561) (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP3 = N3.frac (50276314294522798116530275902135668868782096030902149264352849521) (51778248619937744010902196388003415644148844583316006780711066702294641) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (51778248619937744010902196388003415644148844583316006780711066702294641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50276314294522798116530275902135668868782096030902149264352849521 : Int) * (3690805372897185164241 : Int) * (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 : Int) = (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561 : Int) * 51778248619937744010902196388003415644148844583316006780711066702294641 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP3 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561) (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561 : Int) * 19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 = (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561 : Int) * 19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP3 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 3 q11EdgeS004G020082E0LogP3 q11EdgeS004G020082E0LogP4 q11EdgeS004G020082E0LogP3_exact hBridge19
theorem q11EdgeS004G020082E0LogP5_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082E0LogP5 := by
  have hBridge1 : q11EdgeS004G020082E0LogP5 = N3.frac (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201) (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP4 = N3.frac (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561) (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185560090927692296762724996975142573976020757644976186016344524114752735436074743178561 : Int) * (3690805372897185164241 : Int) * (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 : Int) = (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201 : Int) * 19298777926344784814862985002562356890531953142100341340740049626567916929612927893837028992321 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP4 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201) (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201 : Int) * 7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 = (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201 : Int) * 7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP4 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 4 q11EdgeS004G020082E0LogP4 q11EdgeS004G020082E0LogP5 q11EdgeS004G020082E0LogP4_exact hBridge19
theorem q11EdgeS004G020082E0LogP6_exact : (q11EdgeS004G020082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082E0LogP6 := by
  have hBridge1 : q11EdgeS004G020082E0LogP6 = N3.frac (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441) (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881) := rfl
  have hBridge2 : q11EdgeS004G020082E0LogP5 = N3.frac (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201) (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401) := rfl
  have hBridge3 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hInt4 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge8 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge10 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge9.trans hBridge8
  have hInt11 : (7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (684866180591216953110420135520715901514464329926655852004528865225120769777494842790272033244701145175037201 : Int) * (3690805372897185164241 : Int) * (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 : Int) = (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441 : Int) * 7193036446330473087818729584156283702103860318002583785256693826648470349091166867474894161701644760492009469200176401 * 372719789500828984470481 := rfl
  have hBridge15 : (q11EdgeS004G020082E0LogP5 * (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441) (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441 : Int) * 2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 = (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441 : Int) * 2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 := rfl
  have hBridge19 : (q11EdgeS004G020082E0LogP5 * (q11EdgeS004G020082E0LogY ^ 2)) = q11EdgeS004G020082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0LogY ^ 2) 5 q11EdgeS004G020082E0LogP5 q11EdgeS004G020082E0LogP6 q11EdgeS004G020082E0LogP5_exact hBridge19
def q11EdgeS004G020082E0LogPositive : QI := ⟨((217974939265 : Rat) / 137438953472), ((871899757061 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082E0LogPositive_exact : logPos q11EdgeS004G020082E0LogArgument q11EdgeS004G020082E0LogK = q11EdgeS004G020082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082E0LogArgument q11EdgeS004G020082E0LogK q11EdgeS004G020082E0LogDown q11EdgeS004G020082E0LogUp q11EdgeS004G020082E0LogY q11EdgeS004G020082E0LogH0 q11EdgeS004G020082E0LogP6 q11EdgeS004G020082E0LogPositive
    q11EdgeS004G020082E0LogDown_exact q11EdgeS004G020082E0LogUp_exact q11EdgeS004G020082E0LogY_exact q11EdgeS004G020082E0LogH0_exact q11EdgeS004G020082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0LogDown = N3.frac (335629905865) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G020082E0LogUp = N3.frac (1342519623461) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082E0LogY = N3.frac (60751998921) (610507812809) := rfl
  have hBridge7 : q11EdgeS004G020082E0LogH0 = N3.frac (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652) (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385) := rfl
  have hBridge8 : q11EdgeS004G020082E0LogP6 = N3.frac (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441) (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (335629905865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335629905864 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (610507812809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610507812808 rfl
  have hInt15 : (0 : Int) * 610507812809 ≤ (60751998921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60751998921 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G020082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60751998921 : Int) * (2778514659967197702859710241233808982957203058785321524866971808849756436480601680856082087245195232370149395958539656652 : Int) * (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) = (168800319624309876739526795189809013041336107616503752849356345999777821280182318352799485320607528619385660375882002981658014472492 : Int) * 610507812809 * 2769319031837232138810210889900169225309986222430994757323827123259661084400099243977834252255133232789423645642067914385 := rfl
  have hBridge21 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0) = N3.frac (168800319624309876739526795189809013041336107616503752849356345999777821280182318352799485320607528619385660375882002981658014472492) (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (168800319624309876739526795189809013041336107616503752849356345999777821280182318352799485320607528619385660375882002981658014472492 : Int) * (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) = (337600639248619753479053590379618026082672215233007505698712691999555642560364636705598970641215057238771320751764005963316028944984 : Int) * 1 * 1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) = N3.frac (337600639248619753479053590379618026082672215233007505698712691999555642560364636705598970641215057238771320751764005963316028944984) (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1636763527945003850939559704382526889107997643184764402511591303141093748694516283799958552969998775921808671885672391609549396773639511135348460449346729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60751998921 : Int) * (2527707779041637443274248093915262151691074858753836845055934846166506745466378541744513549195226266010295390827470307872469929441 : Int) * (1636763527945003850939559704382526889107997643184764402511591303141093748694516283799958552969998775921808671885672391609549396773639511135348460449346729 : Int) = (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 610507812809 * 2680987030148084892236823705972392227106067451035263467888373486725178215956796154953886918669444083572559442163979718082444135612374777318881 := rfl
  have hBridge31 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) = N3.frac (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161) (1636763527945003850939559704382526889107997643184764402511591303141093748694516283799958552969998775921808671885672391609549396773639511135348460449346729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (610507812809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60751998921 : Int) * (60751998921 : Int) * (372719789500828984470481 : Int) = (3690805372897185164241 : Int) * 610507812809 * 610507812809 := rfl
  have hBridge36 : (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) = N3.frac (3690805372897185164241) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G020082E0LogY ^ 2) = (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogY) := pow_two q11EdgeS004G020082E0LogY
  have hBridge38 : (q11EdgeS004G020082E0LogY ^ 2) = N3.frac (3690805372897185164241) (372719789500828984470481) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 372719789500828984470481 - (3690805372897185164241 : Int) * 1) * (372719789500828984470481 : Int) = (369028984127931799306240 : Int) * 1 * 372719789500828984470481 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2)) = N3.frac (369028984127931799306240) (372719789500828984470481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1636763527945003850939559704382526889107997643184764402511591303141093748694516283799958552969998775921808671885672391609549396773639511135348460449346729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (372719789500828984470481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1620555706967233803512656112157161633556305162903047860415986189269556165615761685474174191456556547974631734646136773849473885945403046902929062793052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (369028984127931799306240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 372719789500828984470481 * (1620555706967233803512656112157161633556305162903047860415986189269556165615761685474174191456556547974631734646136773849473885945403046902929062793052160 : Int) = (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 1636763527945003850939559704382526889107997643184764402511591303141093748694516283799958552969998775921808671885672391609549396773639511135348460449346729 * (369028984127931799306240 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))) = N3.frac (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161) (1620555706967233803512656112157161633556305162903047860415986189269556165615761685474174191456556547974631734646136773849473885945403046902929062793052160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1620555706967233803512656112157161633556305162903047860415986189269556165615761685474174191456556547974631734646136773849473885945403046902929062793052160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * (810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 : Int) = (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 1 * 1620555706967233803512656112157161633556305162903047860415986189269556165615761685474174191456556547974631734646136773849473885945403046902929062793052160 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2)))) = N3.frac (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161) (810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G020082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G020082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G020082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G020082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1342519623461 : Int) * 274877906944 - (335629905865 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1342519623460 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (335629905865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1342519623460 : Int) = (1 : Int) * 1099511627776 * (335629905865 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) / q11EdgeS004G020082E0LogDown) = N3.frac (1) (1342519623460) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((337600639248619753479053590379618026082672215233007505698712691999555642560364636705598970641215057238771320751764005963316028944984 : Int) * 810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 - (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465) * (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) = (12458442094274028451351436036678850226791338385896866101703040405496633732989996138682270655346462014446632922774239766068298625876640276109134232516536619 : Int) * 1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 * 810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) = N3.frac (12458442094274028451351436036678850226791338385896866101703040405496633732989996138682270655346462014446632922774239766068298625876640276109134232516536619) (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G020082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((12458442094274028451351436036678850226791338385896866101703040405496633732989996138682270655346462014446632922774239766068298625876640276109134232516536619 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) * (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Int) = (9436729505021418549232218715301230067918432122433250254190306294028712756743213921646195514666542890184777543186284443371245050894689063491266458913942954570274207650619 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogK : Rat) * L2.lo)) = N3.frac (9436729505021418549232218715301230067918432122433250254190306294028712756743213921646195514666542890184777543186284443371245050894689063491266458913942954570274207650619) (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((337600639248619753479053590379618026082672215233007505698712691999555642560364636705598970641215057238771320751764005963316028944984 : Int) * 810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 + (153563300264940864367870318908626312904968318144343323415448197958953918786912650809840240598378266531008324558441749441027830959004578133161 : Int) * 1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465) * (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) = (12458442094297677199592236929791502255903266838084231222697269277302612755475675042175455203571177411498783175820015048050298655290558562076820937549043413 : Int) * 1690690905097286029957422933948985822102971613682270784223915431162486139215717739303442054221005365793160471968645946891022618357465 * 810277853483616901756328056078580816778152581451523930207993094634778082807880842737087095728278273987315867323068386924736942972701523451464531396526080 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) = N3.frac (12458442094297677199592236929791502255903266838084231222697269277302612755475675042175455203571177411498783175820015048050298655290558562076820937549043413) (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1342519623460 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12458442094297677199592236929791502255903266838084231222697269277302612755475675042175455203571177411498783175820015048050298655290558562076820937549043413 : Int) * 1342519623460 + (1 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) * (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) = (12458442094344150557320476822252461025655274916409350819658432151883463888390315792447357992559819571134688947354876752546844313398077890216607186588817109 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 * 1342519623460 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) / q11EdgeS004G020082E0LogDown)) = N3.frac (12458442094344150557320476822252461025655274916409350819658432151883463888390315792447357992559819571134688947354876752546844313398077890216607186588817109) (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G020082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12458442094344150557320476822252461025655274916409350819658432151883463888390315792447357992559819571134688947354876752546844313398077890216607186588817109 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160) * (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Int) = (9436729505028105914391618088833533668395117746665407595550324761353004447631842937601056503470956800713872948509579258498865016551846021660620177031664180748588944764101 : Int) * 62391394718238501435237260318050722891917748771767342626015468286877912376206824890755706371077427097023321783876265793204744608898017305762768917532508160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) / q11EdgeS004G020082E0LogDown)) + ((q11EdgeS004G020082E0LogK : Rat) * L2.hi)) = N3.frac (9436729505028105914391618088833533668395117746665407595550324761353004447631842937601056503470956800713872948509579258498865016551846021660620177031664180748588944764101) (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1743799514120 : Int) * 5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 ≤ (9436729505021418549232218715301230067918432122433250254190306294028712756743213921646195514666542890184777543186284443371245050894689063491266458913942954570274207650619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3601912443319882755508716260532521622675215088287416756316372293971958758869724816588209289166166091445876979488171480407299557746675374852908024049012636600729383993344 rfl
  have hInt114 : (9436729505021418549232218715301230067918432122433250254190306294028712756743213921646195514666542890184777543186284443371245050894689063491266458913942954570274207650619 : Int) * 1099511627776 < ((1743799514120 : Int)+1) * 5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2348194627434979213031214113427088638471115628014247846536970552600718126373388213917515271674195226858501700157010727959546966386817791666521079566987363399270616006655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogK : Rat) * L2.lo))) = N3.frac (1743799514120) 1099511627776 := root129_rdn_cert (1743799514120 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1743799514122 : Int)-1) * 5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 < (9436729505028105914391618088833533668395117746665407595550324761353004447631842937601056503470956800713872948509579258498865016551846021660620177031664180748588944764101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5004641124508735685946568565719091598446872894888146806615653762587199135140892526224535587829119288959876012353406888458317654724029893867007107538512872694842839269375 rfl
  have hInt118 : (9436729505028105914391618088833533668395117746665407595550324761353004447631842937601056503470956800713872948509579258498865016551846021660620177031664180748588944764101 : Int) * 1099511627776 ≤ (1743799514122 : Int) * 5950107070754861968539930373959610261146330716301664602853342846572676885243113030505724560840361318304378679645182208366846524133493166519429103616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945465946246126282593361808240518662699457821413517796237689083985477750102220504281188973011242029344502667291775319908528869409463272652421996077487127305157160730624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) / q11EdgeS004G020082E0LogDown)) + ((q11EdgeS004G020082E0LogK : Rat) * L2.hi))) = N3.frac (1743799514122) 1099511627776 := root129_rup_cert (1743799514122 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G020082E0LogPositive.lo = N3.frac (217974939265) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G020082E0LogPositive.hi = N3.frac (871899757061) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1743799514120 : Int) * 137438953472 = (217974939265 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogK : Rat) * L2.lo))) = q11EdgeS004G020082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1743799514122 : Int) * 549755813888 = (871899757061 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E0LogY * q11EdgeS004G020082E0LogP6) / ((1 : Rat) - (q11EdgeS004G020082E0LogY ^ 2))))) + ((q11EdgeS004G020082E0LogUp - q11EdgeS004G020082E0LogDown) / q11EdgeS004G020082E0LogDown)) + ((q11EdgeS004G020082E0LogK : Rat) * L2.hi))) = q11EdgeS004G020082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G020082E0LogValue : QI := ⟨((217974939265 : Rat) / 137438953472), ((871899757061 : Rat) / 549755813888)⟩
theorem q11EdgeS004G020082E0LogValue_exact : logI q11EdgeS004G020082E0LogArgument = q11EdgeS004G020082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082E0LogArgument q11EdgeS004G020082E0LogK q11EdgeS004G020082E0LogPositive q11EdgeS004G020082E0LogValue q11EdgeS004G020082E0LogK_exact q11EdgeS004G020082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0LogArgument = N3.frac (161909711864952930837648076991536871885657521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (161909711864952930837648076991536871885657521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161909711864952930837648076991536871885657520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082E0LogPositive.lo = N3.frac (217974939265) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G020082E0LogPositive.hi = N3.frac (871899757061) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G020082E0LogValue.lo = N3.frac (217974939265) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G020082E0LogValue.hi = N3.frac (871899757061) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (217974939265 : Int) * 137438953472 = (217974939265 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G020082E0LogPositive.lo = q11EdgeS004G020082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (871899757061 : Int) * 549755813888 = (871899757061 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G020082E0LogPositive.hi = q11EdgeS004G020082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082E0AtanMagnitude : Rat := ((11918199406461748783289 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082E0AtanReduced : Rat := ((4457155457550000000000 : Rat) / 11918199406461748783289)
def q11EdgeS004G020082E0AtanRatio : Rat := ((5910422423738251216711 : Rat) / 52129953083396995133156)
def q11EdgeS004G020082E0AtanDown : Rat := ((124661116989 : Rat) / 1099511627776)
def q11EdgeS004G020082E0AtanUp : Rat := ((62330558495 : Rat) / 549755813888)
def q11EdgeS004G020082E0AtanIndex : Nat := 1
theorem q11EdgeS004G020082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082E0AtanArgument = q11EdgeS004G020082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082E0AtanArgument = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (11918199406461748783289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918199406461748783289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082E0AtanMagnitude = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11918199406461748783289 : Int) * 4457155457550000000000 = (11918199406461748783289 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082E0AtanArgument = q11EdgeS004G020082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082E0AtanMagnitude = q11EdgeS004G020082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G020082E0AtanMagnitude = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (1 : Int) * 4457155457550000000000 < (11918199406461748783289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461043948911748783288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4457155457550000000000 * (11918199406461748783289 : Int) = (4457155457550000000000 : Int) * 1 * (11918199406461748783289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082E0AtanMagnitude) = N3.frac (4457155457550000000000) (11918199406461748783289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082E0AtanReduced = N3.frac (4457155457550000000000) (11918199406461748783289) := rfl
  have hInt14 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4457155457550000000000 : Int) * 11918199406461748783289 = (4457155457550000000000 : Int) * 11918199406461748783289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082E0AtanMagnitude) = q11EdgeS004G020082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082E0AtanIndex_exact : atIdx q11EdgeS004G020082E0AtanReduced = q11EdgeS004G020082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G020082E0AtanReduced = N3.frac (4457155457550000000000) (11918199406461748783289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11918199406461748783289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11918199406461748783288 rfl
  have hInt12 : (1 : Int) * 11918199406461748783289 ≤ (4457155457550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23739044253938251216711 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11918199406461748783289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11918199406461748783288 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4457155457550000000000 : Int) * 8 < (3 : Int) * 11918199406461748783289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97354558985246349866 rfl
  have hBridge25 : q11EdgeS004G020082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G020082E0AtanIndex]
theorem q11EdgeS004G020082E0AtanRatio_exact : (q11EdgeS004G020082E0AtanReduced - (q11EdgeS004G020082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082E0AtanReduced * ((q11EdgeS004G020082E0AtanIndex : Rat) / 4)) = q11EdgeS004G020082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G020082E0AtanReduced = N3.frac (4457155457550000000000) (11918199406461748783289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G020082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G020082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47672797625846995133156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4457155457550000000000 : Int) * 4 - (1 : Int) * 11918199406461748783289) * (47672797625846995133156 : Int) = (5910422423738251216711 : Int) * 11918199406461748783289 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082E0AtanReduced - ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (5910422423738251216711) (47672797625846995133156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4457155457550000000000 : Int) * (1 : Int) * (11918199406461748783289 : Int) = (1114288864387500000000 : Int) * 11918199406461748783289 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082E0AtanReduced * ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114288864387500000000) (11918199406461748783289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11918199406461748783289 + (1114288864387500000000 : Int) * 1) * (11918199406461748783289 : Int) = (13032488270849248783289 : Int) * 1 * 11918199406461748783289 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082E0AtanReduced * ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13032488270849248783289) (11918199406461748783289) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47672797625846995133156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11918199406461748783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52129953083396995133156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13032488270849248783289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5910422423738251216711 : Int) * 11918199406461748783289 * (52129953083396995133156 : Int) = (5910422423738251216711 : Int) * 47672797625846995133156 * (13032488270849248783289 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082E0AtanReduced - ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082E0AtanReduced * ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5910422423738251216711) (52129953083396995133156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082E0AtanRatio = N3.frac (5910422423738251216711) (52129953083396995133156) := rfl
  have hInt35 : (52129953083396995133156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (52129953083396995133156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5910422423738251216711 : Int) * 52129953083396995133156 = (5910422423738251216711 : Int) * 52129953083396995133156 := rfl
  have hBridge38 : ((q11EdgeS004G020082E0AtanReduced - ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082E0AtanReduced * ((q11EdgeS004G020082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082E0AtanDown_exact : rdn q11EdgeS004G020082E0AtanRatio = q11EdgeS004G020082E0AtanDown := by
  have hBridge1 : q11EdgeS004G020082E0AtanRatio = N3.frac (5910422423738251216711) (52129953083396995133156) := rfl
  have hInt2 : 0 < (52129953083396995133156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124661116989 : Int) * 52129953083396995133156 ≤ (5910422423738251216711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7781734416100394177452 rfl
  have hInt4 : (5910422423738251216711 : Int) * 1099511627776 < ((124661116989 : Int)+1) * 52129953083396995133156 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44348218667296600955703 rfl
  have hBridge5 : (rdn q11EdgeS004G020082E0AtanRatio) = N3.frac (124661116989) 1099511627776 := root129_rdn_cert (124661116989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124661116989 : Int) * 1099511627776 = (124661116989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082E0AtanRatio) = q11EdgeS004G020082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082E0AtanUp_exact : rup q11EdgeS004G020082E0AtanRatio = q11EdgeS004G020082E0AtanUp := by
  have hBridge1 : q11EdgeS004G020082E0AtanRatio = N3.frac (5910422423738251216711) (52129953083396995133156) := rfl
  have hInt2 : 0 < (52129953083396995133156 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124661116990 : Int)-1) * 52129953083396995133156 < (5910422423738251216711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7781734416100394177451 rfl
  have hInt4 : (5910422423738251216711 : Int) * 1099511627776 ≤ (124661116990 : Int) * 52129953083396995133156 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44348218667296600955704 rfl
  have hBridge5 : (rup q11EdgeS004G020082E0AtanRatio) = N3.frac (124661116990) 1099511627776 := root129_rup_cert (124661116990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082E0AtanUp = N3.frac (62330558495) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124661116990 : Int) * 549755813888 = (62330558495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082E0AtanRatio) = q11EdgeS004G020082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082E0AtanH0 : Rat := ((989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G020082E0AtanH1 : Rat := ((816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G020082E0AtanH2 : Rat := ((134810404913521970655188125730352091035686532554716703168280072032426181077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G020082E0AtanH3 : Rat := ((15917473744033937845016593117072240958770446542135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G020082E0AtanH4 : Rat := ((13158320468960414621932847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082E0AtanP1 : Rat := ((15540394088945144426121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082E0AtanP2 : Rat := ((241503848439721185448887180331523594427106641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082E0AtanP3 : Rat := ((3753064978750147150957811204485333436700029496922317267974412969561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082E0AtanP4 : Rat := ((58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082E0AtanP5 : Rat := ((906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082E0AtanP6 : Rat := ((14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082E0AtanH6_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 6 0 = q11EdgeS004G020082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082E0AtanH5_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 5 1 = q11EdgeS004G020082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15540394088945144426121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH6)) = q11EdgeS004G020082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 5 0 q11EdgeS004G020082E0AtanH6 q11EdgeS004G020082E0AtanH5 q11EdgeS004G020082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae01d047e4561302 : q11EdgeS004G020082E0AtanH4 = N3.frac (13158320468960414621932847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanH4_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 4 2 = q11EdgeS004G020082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH4 = N3.frac (13158320468960414621932847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae01d047e4561302
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15540394088945144426121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15540394088945144426121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH5) = N3.frac (-15540394088945144426121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15540394088945144426121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13158320468960414621932847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH5)) = N3.frac (13158320468960414621932847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13158320468960414621932847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13158320468960414621932847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH5)) = q11EdgeS004G020082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 4 1 q11EdgeS004G020082E0AtanH5 q11EdgeS004G020082E0AtanH4 q11EdgeS004G020082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4174fd7f97f7001c : q11EdgeS004G020082E0AtanH3 = N3.frac (15917473744033937845016593117072240958770446542135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanH3_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 3 3 = q11EdgeS004G020082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH3 = N3.frac (15917473744033937845016593117072240958770446542135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4174fd7f97f7001c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH4 = N3.frac (13158320468960414621932847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae01d047e4561302
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15540394088945144426121 : Int) * (13158320468960414621932847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-22720609515142036460562863258124608206401632943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH4) = N3.frac (-22720609515142036460562863258124608206401632943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-22720609515142036460562863258124608206401632943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15917473744033937845016593117072240958770446542135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH4)) = N3.frac (15917473744033937845016593117072240958770446542135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15917473744033937845016593117072240958770446542135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15917473744033937845016593117072240958770446542135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH4)) = q11EdgeS004G020082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 3 2 q11EdgeS004G020082E0AtanH4 q11EdgeS004G020082E0AtanH3 q11EdgeS004G020082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_949fc8228e467eed : q11EdgeS004G020082E0AtanH2 = N3.frac (134810404913521970655188125730352091035686532554716703168280072032426181077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanH2_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 2 4 = q11EdgeS004G020082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH2 = N3.frac (134810404913521970655188125730352091035686532554716703168280072032426181077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_949fc8228e467eed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH3 = N3.frac (15917473744033937845016593117072240958770446542135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4174fd7f97f7001c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15540394088945144426121 : Int) * (15917473744033937845016593117072240958770446542135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-247363814882724544545156365370526936605945500941191321416721093421108335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH3) = N3.frac (-247363814882724544545156365370526936605945500941191321416721093421108335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-247363814882724544545156365370526936605945500941191321416721093421108335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134810404913521970655188125730352091035686532554716703168280072032426181077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH3)) = N3.frac (134810404913521970655188125730352091035686532554716703168280072032426181077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134810404913521970655188125730352091035686532554716703168280072032426181077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134810404913521970655188125730352091035686532554716703168280072032426181077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH3)) = q11EdgeS004G020082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 2 3 q11EdgeS004G020082E0AtanH3 q11EdgeS004G020082E0AtanH2 q11EdgeS004G020082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd21175e8e047d42 : q11EdgeS004G020082E0AtanH1 = N3.frac (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanH1_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 1 5 = q11EdgeS004G020082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH1 = N3.frac (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd21175e8e047d42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH2 = N3.frac (134810404913521970655188125730352091035686532554716703168280072032426181077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_949fc8228e467eed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15540394088945144426121 : Int) * (134810404913521970655188125730352091035686532554716703168280072032426181077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2095006819646398286815125397215587101154128008607735286773866602988647139877116257793316794712317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH2) = N3.frac (-2095006819646398286815125397215587101154128008607735286773866602988647139877116257793316794712317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2095006819646398286815125397215587101154128008607735286773866602988647139877116257793316794712317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH2)) = N3.frac (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH2)) = q11EdgeS004G020082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 1 4 q11EdgeS004G020082E0AtanH2 q11EdgeS004G020082E0AtanH1 q11EdgeS004G020082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a14f3dbd8917270a : q11EdgeS004G020082E0AtanH0 = N3.frac (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanH0_exact : hsum (-q11EdgeS004G020082E0AtanDown ^ 2) 0 6 = q11EdgeS004G020082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge8 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (-15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E0AtanH0 = N3.frac (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a14f3dbd8917270a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E0AtanH1 = N3.frac (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd21175e8e047d42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15540394088945144426121 : Int) * (816069988370611186861637980683630802818578857081488110569289419202588653005915262985460453086444809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4227349741146726280694791534360173283593274708513186330295447587244519340062665677270372345985045358607072571402148151963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH1) = N3.frac (-4227349741146726280694791534360173283593274708513186330295447587244519340062665677270372345985045358607072571402148151963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4227349741146726280694791534360173283593274708513186330295447587244519340062665677270372345985045358607072571402148151963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH1)) = N3.frac (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082E0AtanDown ^ 2)) * q11EdgeS004G020082E0AtanH1)) = q11EdgeS004G020082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E0AtanDown ^ 2) 0 5 q11EdgeS004G020082E0AtanH1 q11EdgeS004G020082E0AtanH0 q11EdgeS004G020082E0AtanH1_exact hBridge33
theorem q11EdgeS004G020082E0AtanP0_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3384bf668f58582c : q11EdgeS004G020082E0AtanP1 = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP1_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP1 = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3384bf668f58582c
  have hBridge2 : q11EdgeS004G020082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP0 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15540394088945144426121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15540394088945144426121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP0 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 0 q11EdgeS004G020082E0AtanP0 q11EdgeS004G020082E0AtanP1 q11EdgeS004G020082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_858e55f99aa0eb8c : q11EdgeS004G020082E0AtanP2 = N3.frac (241503848439721185448887180331523594427106641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP2_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP2 = N3.frac (241503848439721185448887180331523594427106641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_858e55f99aa0eb8c
  have hBridge2 : q11EdgeS004G020082E0AtanP1 = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3384bf668f58582c
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15540394088945144426121 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (241503848439721185448887180331523594427106641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP1 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (241503848439721185448887180331523594427106641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241503848439721185448887180331523594427106641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (241503848439721185448887180331523594427106641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP1 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 1 q11EdgeS004G020082E0AtanP1 q11EdgeS004G020082E0AtanP2 q11EdgeS004G020082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e8fb464e43cf883 : q11EdgeS004G020082E0AtanP3 = N3.frac (3753064978750147150957811204485333436700029496922317267974412969561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP3_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP3 = N3.frac (3753064978750147150957811204485333436700029496922317267974412969561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e8fb464e43cf883
  have hBridge2 : q11EdgeS004G020082E0AtanP2 = N3.frac (241503848439721185448887180331523594427106641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_858e55f99aa0eb8c
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (241503848439721185448887180331523594427106641 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3753064978750147150957811204485333436700029496922317267974412969561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP2 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (3753064978750147150957811204485333436700029496922317267974412969561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3753064978750147150957811204485333436700029496922317267974412969561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3753064978750147150957811204485333436700029496922317267974412969561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP2 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 2 q11EdgeS004G020082E0AtanP2 q11EdgeS004G020082E0AtanP3 q11EdgeS004G020082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f8c7631240aee212 : q11EdgeS004G020082E0AtanP4 = N3.frac (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP4_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP4 = N3.frac (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8c7631240aee212
  have hBridge2 : q11EdgeS004G020082E0AtanP3 = N3.frac (3753064978750147150957811204485333436700029496922317267974412969561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e8fb464e43cf883
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3753064978750147150957811204485333436700029496922317267974412969561 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP3 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP3 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 3 q11EdgeS004G020082E0AtanP3 q11EdgeS004G020082E0AtanP4 q11EdgeS004G020082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff93c5d375332ae8 : q11EdgeS004G020082E0AtanP5 = N3.frac (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP5_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP5 = N3.frac (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff93c5d375332ae8
  have hBridge2 : q11EdgeS004G020082E0AtanP4 = N3.frac (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f8c7631240aee212
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58324108811195820859410443668440358448747414875588375525382294937393453473595590786302881 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP4 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP4 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 4 q11EdgeS004G020082E0AtanP4 q11EdgeS004G020082E0AtanP5 q11EdgeS004G020082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_305813623f482d78 : q11EdgeS004G020082E0AtanP6 = N3.frac (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanP6_exact : (q11EdgeS004G020082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G020082E0AtanP6 = N3.frac (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_305813623f482d78
  have hBridge2 : q11EdgeS004G020082E0AtanP5 = N3.frac (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff93c5d375332ae8
  have hBridge3 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124661116989 : Int) * (124661116989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15540394088945144426121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E0AtanDown ^ 2) = (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanDown) := pow_two q11EdgeS004G020082E0AtanDown
  have hBridge10 : (q11EdgeS004G020082E0AtanDown ^ 2) = N3.frac (15540394088945144426121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906379635812500949045265571596408583420917237723033755760045183983097645508704682365212381949923719610033954601 : Int) * (15540394088945144426121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E0AtanP5 * (q11EdgeS004G020082E0AtanDown ^ 2)) = N3.frac (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E0AtanP5 * (q11EdgeS004G020082E0AtanDown ^ 2)) = q11EdgeS004G020082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E0AtanDown ^ 2) 5 q11EdgeS004G020082E0AtanP5 q11EdgeS004G020082E0AtanP6 q11EdgeS004G020082E0AtanP5_exact hBridge19
def q11EdgeS004G020082E0AtanSeries : QI := ⟨((1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539 : Rat) / (5005 * 2 ^ 520)), ((1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G020082E0AtanShifted : QI := ⟨((586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211 : Rat) / (477313995361328125 * 2 ^ 520)), ((586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G020082E0AtanPositive : QI := ⟨((1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Rat) / (477313995361328125 * 2 ^ 520)), ((1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G020082E0AtanValue : QI := ⟨((666810449517 : Rat) / 549755813888), ((333405224759 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b9e1e6d666120c42 : q11EdgeS004G020082E0AtanSeries.lo = N3.frac (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34397aa62bfe7bbe : q11EdgeS004G020082E0AtanSeries.hi = N3.frac (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanSeries_exact : atser q11EdgeS004G020082E0AtanRatio = q11EdgeS004G020082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082E0AtanRatio q11EdgeS004G020082E0AtanDown q11EdgeS004G020082E0AtanUp q11EdgeS004G020082E0AtanH0 q11EdgeS004G020082E0AtanP6 q11EdgeS004G020082E0AtanSeries
    q11EdgeS004G020082E0AtanDown_exact q11EdgeS004G020082E0AtanUp_exact q11EdgeS004G020082E0AtanH0_exact q11EdgeS004G020082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0AtanDown = N3.frac (124661116989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082E0AtanUp = N3.frac (62330558495) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082E0AtanH0 = N3.frac (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a14f3dbd8917270a
  have hBridge7 : q11EdgeS004G020082E0AtanP6 = N3.frac (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_305813623f482d78
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124661116989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124661116989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (124661116989 : Int) * (989938853322313080736834089686799398333343455530737866109508404680904815136421194255143088666868019744215648638105636797797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (123406883205969382281819476775929418164607740129434832212569645521205030374094820491819487291235234257556428830919405312190515154473233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) = N3.frac (123406883205969382281819476775929418164607740129434832212569645521205030374094820491819487291235234257556428830919405312190515154473233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124661116989 : Int) * (14085496734720842485775201522269924063345403685050325737073015395614742125786928683494495337443126729951085446491192054822686312532721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) = N3.frac (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat)) = N3.frac (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((123406883205969382281819476775929418164607740129434832212569645521205030374094820491819487291235234257556428830919405312190515154473233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) - ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat))) = N3.frac (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((123406883205969382281819476775929418164607740129434832212569645521205030374094820491819487291235234257556428830919405312190515154473233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1755913756295212443375863965322741892496847615497490367061816826667727485715790870300107036598512653416385273092573792304318200057890549471497069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1939466976536899602041122115748401546549515631881839897318600817815423545550549200177246536241668852888347702466631888671993270371212939377366631698669339602669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) + ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat))) = N3.frac (1939466976536899602041122115748401546549515631881839897318600817815423545550549200177246536241668852888347702466631888671993270371212939377366631698669339602669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62330558495 : Int) * 1099511627776 - (124661116989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082E0AtanUp - q11EdgeS004G020082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1939466976536899602041122115748401546549515631881839897318600817815423545550549200177246536241668852888347702466631888671993270371212939377366631698669339602669 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) + ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G020082E0AtanUp - q11EdgeS004G020082E0AtanDown)) = N3.frac (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082E0AtanSeries.lo = N3.frac (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e1e6d666120c42
  have hBridge52 : q11EdgeS004G020082E0AtanSeries.hi = N3.frac (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34397aa62bfe7bbe
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) - ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat))) = q11EdgeS004G020082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanH0) + ((q11EdgeS004G020082E0AtanDown * q11EdgeS004G020082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G020082E0AtanUp - q11EdgeS004G020082E0AtanDown)) = q11EdgeS004G020082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_74f101bfbb32b4a9 : q11EdgeS004G020082E0AtanShifted.lo = N3.frac (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24d69d4978ce052e : q11EdgeS004G020082E0AtanShifted.hi = N3.frac (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanShifted_exact : atanS q11EdgeS004G020082E0AtanReduced = q11EdgeS004G020082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082E0AtanReduced q11EdgeS004G020082E0AtanRatio q11EdgeS004G020082E0AtanIndex q11EdgeS004G020082E0AtanSeries q11EdgeS004G020082E0AtanShifted
    q11EdgeS004G020082E0AtanIndex_exact q11EdgeS004G020082E0AtanRatio_exact q11EdgeS004G020082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082E0AtanSeries.lo = N3.frac (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e1e6d666120c42
  have hBridge9 : q11EdgeS004G020082E0AtanSeries.hi = N3.frac (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34397aa62bfe7bbe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1939466976535547548448774802167002131296217120624617324654667750232785946594015050013245377271537770470166847723501272011711988551138614363322055975576286859539 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G020082E0AtanSeries.lo) = N3.frac (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1939466976552523953535453656866466440684630429242111631022638998425473626133474185730039463170370984934180479782286822462255910518804656495641469566627321933549 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G020082E0AtanSeries.hi) = N3.frac (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082E0AtanShifted.lo = N3.frac (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f101bfbb32b4a9
  have hBridge21 : q11EdgeS004G020082E0AtanShifted.hi = N3.frac (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d69d4978ce052e
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G020082E0AtanSeries.lo) = q11EdgeS004G020082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G020082E0AtanSeries.hi) = q11EdgeS004G020082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82d32663242d3e3b : q11EdgeS004G020082E0AtanPositive.lo = N3.frac (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77d74d12c182f5cb : q11EdgeS004G020082E0AtanPositive.hi = N3.frac (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E0AtanPositive_exact : atanP q11EdgeS004G020082E0AtanMagnitude = q11EdgeS004G020082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082E0AtanMagnitude q11EdgeS004G020082E0AtanReduced q11EdgeS004G020082E0AtanShifted q11EdgeS004G020082E0AtanPositive
    q11EdgeS004G020082E0AtanReduced_exact q11EdgeS004G020082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0AtanMagnitude = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (1 : Int) * 4457155457550000000000 < (11918199406461748783289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7461043948911748783288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082E0AtanShifted.lo = N3.frac (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74f101bfbb32b4a9
  have hBridge24 : q11EdgeS004G020082E0AtanShifted.hi = N3.frac (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24d69d4978ce052e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (586318367240344697336068609908361352160253710608155092574426312569330049886060000383669636413885654650298364279243208986160690910534383096177701729081377676668783175240767837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082E0AtanShifted.hi) = N3.frac (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (586318367238725701181184541706493484593964026110617796334534805242259344175317200116448402136948314581015160862390626960803893691622219950464352468656800261556103406526146211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082E0AtanShifted.lo) = N3.frac (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082E0AtanPositive.lo = N3.frac (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d32663242d3e3b
  have hBridge46 : q11EdgeS004G020082E0AtanPositive.hi = N3.frac (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d74d12c182f5cb
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082E0AtanShifted.hi) = q11EdgeS004G020082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082E0AtanShifted.lo) = q11EdgeS004G020082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082E0AtanValue_exact : atanI q11EdgeS004G020082E0AtanArgument = q11EdgeS004G020082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082E0AtanArgument q11EdgeS004G020082E0AtanMagnitude q11EdgeS004G020082E0AtanPositive q11EdgeS004G020082E0AtanValue
    q11EdgeS004G020082E0AtanMagnitude_exact q11EdgeS004G020082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0AtanArgument = N3.frac (11918199406461748783289) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (11918199406461748783289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918199406461748783289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082E0AtanPositive.lo = N3.frac (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82d32663242d3e3b
  have hBridge10 : q11EdgeS004G020082E0AtanPositive.hi = N3.frac (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77d74d12c182f5cb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1333620899034 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1305220567910027305204598013053445094658975483979936863404553083435497601939590836263973154974447685832557475383558504490670094454575517622898783863734046230328577462766665728 rfl
  have hInt13 : (1987167519255266072660927904298905143054127713162058969413105057060960745023351294350619913330546273292665727498296023726086999696102516393500495157431393894829541239442122403 : Int) * 1099511627776 < ((1333620899034 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 333111431341991700737003430208768281025453860064617063731834246296617363160948778455103526234667344821461310022285311049443142446640121600292144194748641769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G020082E0AtanPositive.lo) = N3.frac (1333620899034) 1099511627776 := root129_rdn_cert (1333620899034 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1333620899036 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1446993675284500557143216159659096398006587073385551973934345319034970625092817134196436345677295715157835719320467369390928001898584149065040294350115400579257458715938258943 rfl
  have hInt17 : (1987167519256885068824003632497033105650125404875907332531418711108254220369776031266501722432986311435544314321194180904713890842043898616914410602362049506058175648449157469 : Int) * 1099511627776 ≤ (1333620899036 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 191338323967518448798385283603116977677842270659001953202042010697144340007722480522640335531819315496183066085376446149185235002631490158150633708367287420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G020082E0AtanPositive.hi) = N3.frac (1333620899036) 1099511627776 := root129_rup_cert (1333620899036 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082E0AtanValue.lo = N3.frac (666810449517) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G020082E0AtanValue.hi = N3.frac (333405224759) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1333620899034 : Int) * 549755813888 = (666810449517 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082E0AtanPositive.lo) = q11EdgeS004G020082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1333620899036 : Int) * 274877906944 = (333405224759 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082E0AtanPositive.hi) = q11EdgeS004G020082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082E0 : EV := ⟨⟨((140310116263 : Rat) / 274877906944), ((561240465057 : Rat) / 1099511627776)⟩, ⟨((217974939265 : Rat) / 274877906944), ((871899757061 : Rat) / 1099511627776)⟩, ⟨((666810449517 : Rat) / 549755813888), ((333405224759 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G020082E0AtU_exact : edge q11EdgeS004G020082E0U q11EdgeS004G020082Y = q11EdgeS004G020082E0 := by
  refine q11Edge082_exact q11EdgeS004G020082E0U q11EdgeS004G020082Y q11EdgeS004G020082E0LogArgument q11EdgeS004G020082E0AtanArgument q11EdgeS004G020082E0LogValue q11EdgeS004G020082E0AtanValue q11EdgeS004G020082E0
    q11EdgeS004G020082E0LogArgument_exact q11EdgeS004G020082E0AtanArgument_exact q11EdgeS004G020082E0LogValue_exact q11EdgeS004G020082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E0U = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (5757660409708729805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5757660409708729804999 rfl
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (11918199406461748783289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11918199406461748783289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082E0LogValue.lo = N3.frac (217974939265) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G020082E0LogValue.hi = N3.frac (871899757061) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (217974939265 : Int) * (274877906944 : Int) = (217974939265 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) = N3.frac (217974939265) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (871899757061 : Int) * (1099511627776 : Int) = (871899757061 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) = N3.frac (871899757061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082E0AtanValue.lo = N3.frac (666810449517) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G020082E0AtanValue.hi = N3.frac (333405224759) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((217974939265 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-56902967679 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) - (1 : Rat)) = N3.frac (-56902967679) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11918199406461748783289 : Int) * (-56902967679 : Int) * (1582653642315069145483229265920000 : Int) = (-678180915617769874765311542316231 : Int) * 5757660409708729805000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) - (1 : Rat))) = N3.frac (-678180915617769874765311542316231) (1582653642315069145483229265920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (666810449517 : Int) * (4945792632234591079635091456 : Int) = (4643871615962602049223984375 : Int) * 1151532081941745961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.lo) = N3.frac (4643871615962602049223984375) (4945792632234591079635091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1582653642315069145483229265920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-678180915617769874765311542316231 : Int) * 4945792632234591079635091456 + (4643871615962602049223984375 : Int) * 1582653642315069145483229265920000) * (1582653642315069145483229265920000 : Int) = (807858001490262780986363457683769 : Int) * 1582653642315069145483229265920000 * 4945792632234591079635091456 := rfl
  have hBridge57 : ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.lo)) = N3.frac (807858001490262780986363457683769) (1582653642315069145483229265920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((871899757061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227611870715 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) - (1 : Rat)) = N3.frac (-227611870715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11918199406461748783289 : Int) * (-227611870715 : Int) * (1266122913852055316386583412736000 : Int) = (-542544732491832259930956884096327 : Int) * 5757660409708729805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) - (1 : Rat))) = N3.frac (-542544732491832259930956884096327) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (333405224759 : Int) * (2472896316117295539817545728 : Int) = (2321935807984783177313203125 : Int) * 1151532081941745961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.hi) = N3.frac (2321935807984783177313203125) (2472896316117295539817545728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1266122913852055316386583412736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-542544732491832259930956884096327 : Int) * 2472896316117295539817545728 + (2321935807984783177313203125 : Int) * 1266122913852055316386583412736000) * (1266122913852055316386583412736000 : Int) = (646286401196376726853403115903673 : Int) * 1266122913852055316386583412736000 * 2472896316117295539817545728 := rfl
  have hBridge77 : ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.hi)) = N3.frac (646286401196376726853403115903673) (1266122913852055316386583412736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1582653642315069145483229265920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (561240465052 : Int) * 1582653642315069145483229265920000 ≤ (807858001490262780986363457683769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1273991017761229744967173216927744 rfl
  have hInt80 : (807858001490262780986363457683769 : Int) * 1099511627776 < ((561240465052 : Int)+1) * 1582653642315069145483229265920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308662624553839400516056048992255 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.lo))) = N3.frac (561240465052) 1099511627776 := root129_rdn_cert (561240465052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1266122913852055316386583412736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((561240465057 : Int)-1) * 1266122913852055316386583412736000 < (646286401196376726853403115903673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535818625664898449469660094005247 rfl
  have hInt84 : (646286401196376726853403115903673 : Int) * 1099511627776 ≤ (561240465057 : Int) * 1266122913852055316386583412736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730304288187156866916923318730752 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.hi))) = N3.frac (561240465057) 1099511627776 := root129_rup_cert (561240465057 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082E0.g.lo = N3.frac (140310116263) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (561240465052 : Int) * 274877906944 = (140310116263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.lo))) = q11EdgeS004G020082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082E0.g.hi = N3.frac (561240465057) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (561240465057 : Int) * 1099511627776 = (561240465057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E0AtanValue.hi))) = q11EdgeS004G020082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082E0.l.lo = N3.frac (217974939265) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (217974939265 : Int) * 274877906944 = (217974939265 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.lo) = q11EdgeS004G020082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082E0.l.hi = N3.frac (871899757061) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (871899757061 : Int) * 1099511627776 = (871899757061 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E0LogValue.hi) = q11EdgeS004G020082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082E0.a.lo = N3.frac (666810449517) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (666810449517 : Int) * 549755813888 = (666810449517 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G020082E0AtanValue.lo = q11EdgeS004G020082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082E0.a.hi = N3.frac (333405224759) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (333405224759 : Int) * 274877906944 = (333405224759 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G020082E0AtanValue.hi = q11EdgeS004G020082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082E0_exact : edge (q11EdgeS004G020082X) q11EdgeS004G020082Y = q11EdgeS004G020082E0 := by
  rw [q11EdgeS004G020082E0U_exact]
  exact q11EdgeS004G020082E0AtU_exact

end Li2Lean.P0.Q11Data
end
