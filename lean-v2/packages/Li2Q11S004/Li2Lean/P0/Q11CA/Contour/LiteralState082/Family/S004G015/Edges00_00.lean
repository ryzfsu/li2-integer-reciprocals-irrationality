/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G015.Coordinates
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
def q11EdgeS004G015082P00U : Rat := ((10283933924008184799 : Rat) / 5495913327066005000)
def q11EdgeS004G015082P00LogArgument : Rat := ((121458330387042342677792165792934670401 : Rat) / 30205063298621724447301626660025000000)
def q11EdgeS004G015082P00AtanArgument : Rat := ((3427977974669394933 : Rat) / 1320733526562500000)
theorem q11EdgeS004G015082P00U_exact : q11EdgeS004G015082X - pinnedEdge 0 = q11EdgeS004G015082P00U := by
  have hBridge1 : q11EdgeS004G015082X = N3.frac (11657912255774686049) (5495913327066005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11657912255774686049 : Int) * 32 - (8 : Int) * 5495913327066005000) * (5495913327066005000 : Int) = (10283933924008184799 : Int) * 5495913327066005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G015082X - pinnedEdge 0) = N3.frac (10283933924008184799) (5495913327066005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G015082P00U = N3.frac (10283933924008184799) (5495913327066005000) := rfl
  have hInt9 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10283933924008184799 : Int) * 5495913327066005000 = (10283933924008184799 : Int) * 5495913327066005000 := rfl
  have hBridge12 : (q11EdgeS004G015082X - pinnedEdge 0) = q11EdgeS004G015082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G015082P00LogArgument_exact : q11EdgeS004G015082P00U ^ 2 + q11EdgeS004G015082Y ^ 2 = q11EdgeS004G015082P00LogArgument := by
  have hBridge1 : q11EdgeS004G015082P00U = N3.frac (10283933924008184799) (5495913327066005000) := rfl
  have hInt2 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10283933924008184799 : Int) * (10283933924008184799 : Int) * (30205063298621724447301626660025000000 : Int) = (105759296953366381640194509542934670401 : Int) * 5495913327066005000 * 5495913327066005000 := rfl
  have hBridge6 : (q11EdgeS004G015082P00U * q11EdgeS004G015082P00U) = N3.frac (105759296953366381640194509542934670401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00U ^ 2) = (q11EdgeS004G015082P00U * q11EdgeS004G015082P00U) := pow_two q11EdgeS004G015082P00U
  have hBridge8 : (q11EdgeS004G015082P00U ^ 2) = N3.frac (105759296953366381640194509542934670401) (30205063298621724447301626660025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt10 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792440115937500 : Int) * (792440115937500 : Int) * (1208202531944868977892065066401 : Int) = (627961337347038441503906250000 : Int) * 1099182665413201 * 1099182665413201 := rfl
  have hBridge14 : (q11EdgeS004G015082Y * q11EdgeS004G015082Y) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G015082Y ^ 2) = (q11EdgeS004G015082Y * q11EdgeS004G015082Y) := pow_two q11EdgeS004G015082Y
  have hBridge16 : (q11EdgeS004G015082Y ^ 2) = N3.frac (627961337347038441503906250000) (1208202531944868977892065066401) := hBridge15.trans hBridge14
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208202531944868977892065066401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((105759296953366381640194509542934670401 : Int) * 1208202531944868977892065066401 + (627961337347038441503906250000 : Int) * 30205063298621724447301626660025000000) * (30205063298621724447301626660025000000 : Int) = (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 * 1208202531944868977892065066401 := rfl
  have hBridge21 : ((q11EdgeS004G015082P00U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G015082P00LogArgument = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := rfl
  have hInt23 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 = (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 := rfl
  have hBridge26 : ((q11EdgeS004G015082P00U ^ 2) + (q11EdgeS004G015082Y ^ 2)) = q11EdgeS004G015082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G015082P00AtanArgument_exact : q11EdgeS004G015082P00U / q11EdgeS004G015082Y = q11EdgeS004G015082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G015082P00U = N3.frac (10283933924008184799) (5495913327066005000) := rfl
  have hBridge2 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
  have hInt3 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (792440115937500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10283933924008184799 : Int) * 1099182665413201 * (1320733526562500000 : Int) = (3427977974669394933 : Int) * 5495913327066005000 * (792440115937500 : Int) := rfl
  have hBridge8 : (q11EdgeS004G015082P00U / q11EdgeS004G015082Y) = N3.frac (3427977974669394933) (1320733526562500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G015082P00AtanArgument = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hInt10 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3427977974669394933 : Int) * 1320733526562500000 = (3427977974669394933 : Int) * 1320733526562500000 := rfl
  have hBridge13 : (q11EdgeS004G015082P00U / q11EdgeS004G015082Y) = q11EdgeS004G015082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G015082P00LogK : Int := 2
def q11EdgeS004G015082P00LogDown : Rat := ((552659190077 : Rat) / 549755813888)
def q11EdgeS004G015082P00LogUp : Rat := ((1105318380155 : Rat) / 1099511627776)
def q11EdgeS004G015082P00LogY : Rat := ((2903376189 : Rat) / 1102415003965)
theorem q11EdgeS004G015082P00LogK_exact : logRed q11EdgeS004G015082P00LogArgument = q11EdgeS004G015082P00LogK := by
  have hBridge1 : q11EdgeS004G015082P00LogArgument = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := rfl
  have hInt2 : (30205063298621724447301626660025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-297656470500999154463237135787510399 : Int) * 121458330387042342677792165792934670401 + (1196913827940925234086971214903615337 : Int) * 30205063298621724447301626660025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G015082P00LogArgument.num = (121458330387042342677792165792934670401 : Int) ∧ q11EdgeS004G015082P00LogArgument.den = (30205063298621724447301626660025000000 : Nat) := N3.canonical hInt2 (-297656470500999154463237135787510399) (1196913827940925234086971214903615337) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 121458330387042342677792165792934670401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121458330387042342677792165792934670401 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121458330387042342677792165792934670401 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 30205063298621724447301626660025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30205063298621724447301626660025000000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30205063298621724447301626660025000000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121458330387042342677792165792934670401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G015082P00LogArgument / pow2z (2 : Int)) = N3.frac (121458330387042342677792165792934670401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (121458330387042342677792165792934670401 : Int) * 3 ≤ (4 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118906021616820563123449529181595988797 rfl
  have hBridge42 : (q11EdgeS004G015082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (120820253194486897789206506640100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120820253194486897789206506640099999999 rfl
  have hInt45 : (2 : Int) * 120820253194486897789206506640100000000 ≤ (121458330387042342677792165792934670401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122734484772153232454963484098604011203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G015082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G015082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G015082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121458330387042342677792165792934670401 : Int) - (Nat.log2 30205063298621724447301626660025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G015082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G015082P00LogDown_exact : rdn (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK) = q11EdgeS004G015082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogArgument = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121458330387042342677792165792934670401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK) = N3.frac (121458330387042342677792165792934670401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1105318380154 : Int) * 120820253194486897789206506640100000000 ≤ (121458330387042342677792165792934670401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85728508353359232377688152054156658176 rfl
  have hInt18 : (121458330387042342677792165792934670401 : Int) * 1099511627776 < ((1105318380154 : Int)+1) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35091744841127665411518354585943341823 rfl
  have hBridge19 : (rdn (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK)) = N3.frac (1105318380154) 1099511627776 := root129_rdn_cert (1105318380154 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P00LogDown = N3.frac (552659190077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1105318380154 : Int) * 549755813888 = (552659190077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK)) = q11EdgeS004G015082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P00LogUp_exact : rup (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK) = q11EdgeS004G015082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G015082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G015082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G015082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogArgument = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := rfl
  have hInt10 : (30205063298621724447301626660025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (120820253194486897789206506640100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121458330387042342677792165792934670401 : Int) * 1 * (120820253194486897789206506640100000000 : Int) = (121458330387042342677792165792934670401 : Int) * 30205063298621724447301626660025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK) = N3.frac (121458330387042342677792165792934670401) (120820253194486897789206506640100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (120820253194486897789206506640100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1105318380155 : Int)-1) * 120820253194486897789206506640100000000 < (121458330387042342677792165792934670401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85728508353359232377688152054156658175 rfl
  have hInt18 : (121458330387042342677792165792934670401 : Int) * 1099511627776 ≤ (1105318380155 : Int) * 120820253194486897789206506640100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35091744841127665411518354585943341824 rfl
  have hBridge19 : (rup (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK)) = N3.frac (1105318380155) 1099511627776 := root129_rup_cert (1105318380155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G015082P00LogUp = N3.frac (1105318380155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1105318380155 : Int) * 1099511627776 = (1105318380155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G015082P00LogArgument / pow2z q11EdgeS004G015082P00LogK)) = q11EdgeS004G015082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G015082P00LogY_exact : logCoordinate q11EdgeS004G015082P00LogDown = q11EdgeS004G015082P00LogY := by
  have hBridge1 : q11EdgeS004G015082P00LogDown = N3.frac (552659190077) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((552659190077 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (2903376189 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G015082P00LogDown - (1 : Rat)) = N3.frac (2903376189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((552659190077 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1102415003965 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G015082P00LogDown + (1 : Rat)) = N3.frac (1102415003965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2903376189 : Int) * 549755813888 * (1102415003965 : Int) = (2903376189 : Int) * 549755813888 * (1102415003965 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G015082P00LogDown - (1 : Rat)) / (q11EdgeS004G015082P00LogDown + (1 : Rat))) = N3.frac (2903376189) (1102415003965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G015082P00LogDown = ((q11EdgeS004G015082P00LogDown - (1 : Rat)) / (q11EdgeS004G015082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G015082P00LogDown = N3.frac (2903376189) (1102415003965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt23 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2903376189 : Int) * 1102415003965 = (2903376189 : Int) * 1102415003965 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G015082P00LogDown = q11EdgeS004G015082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G015082P00LogH0 : Rat := ((29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876 : Rat) / 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875)
def q11EdgeS004G015082P00LogH1 : Rat := ((23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043 : Rat) / 71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625)
def q11EdgeS004G015082P00LogH2 : Rat := ((3949076300113839800485262341983018172175804711526988261474167354373647136 : Rat) / 19745283674618867671426546043179267257741934768856537966740181148195921875)
def q11EdgeS004G015082P00LogH3 : Rat := ((16247086386421601193974751043879819392708061603687 : Rat) / 113728991161149916895864971546519356393799993548125)
def q11EdgeS004G015082P00LogH4 : Rat := ((13368583116978314292406964 : Rat) / 120316565255747945606401275)
def q11EdgeS004G015082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P00LogP1 : Rat := ((8429593294852163721 : Rat) / 1215318840967150965721225)
def q11EdgeS004G015082P00LogP2 : Rat := ((71058043116616557612589556955388565841 : Rat) / 1476999885209739180465778851253498134984415500625)
def q11EdgeS004G015082P00LogP3 : Rat := ((598990403801146880449683981950929705078416421521920054361 : Rat) / 1795025788601715242856958731198115205249266797168776178794561922563265625)
def q11EdgeS004G015082P00LogP4 : Rat := ((5049245491562937744294153668384318934327817907889710498797224931722792037281 : Rat) / 2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625)
def q11EdgeS004G015082P00LogP5 : Rat := ((42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601 : Rat) / 2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625)
def q11EdgeS004G015082P00LogP6 : Rat := ((358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321 : Rat) / 3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625)
theorem q11EdgeS004G015082P00LogH6_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 6 0 = q11EdgeS004G015082P00LogH6 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G015082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G015082P00LogH5_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 5 1 = q11EdgeS004G015082P00LogH5 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1215318840967150965721225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH6)) = q11EdgeS004G015082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 5 0 q11EdgeS004G015082P00LogH6 q11EdgeS004G015082P00LogH5 q11EdgeS004G015082P00LogH6_exact hBridge32
theorem q11EdgeS004G015082P00LogH4_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 4 2 = q11EdgeS004G015082P00LogH4 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH4 = N3.frac (13368583116978314292406964) (120316565255747945606401275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13368507250638660622933475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (1 : Int) * (13368507250638660622933475 : Int) = (8429593294852163721 : Int) * 1215318840967150965721225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH5) = N3.frac (8429593294852163721) (13368507250638660622933475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13368507250638660622933475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120316565255747945606401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13368507250638660622933475 + (8429593294852163721 : Int) * 9) * (120316565255747945606401275 : Int) = (13368583116978314292406964 : Int) * 9 * 13368507250638660622933475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH5)) = N3.frac (13368583116978314292406964) (120316565255747945606401275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120316565255747945606401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120316565255747945606401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13368583116978314292406964 : Int) * 120316565255747945606401275 = (13368583116978314292406964 : Int) * 120316565255747945606401275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH5)) = q11EdgeS004G015082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 4 1 q11EdgeS004G015082P00LogH5 q11EdgeS004G015082P00LogH4 q11EdgeS004G015082P00LogH5_exact hBridge32
theorem q11EdgeS004G015082P00LogH3_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 3 3 = q11EdgeS004G015082P00LogH3 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH3 = N3.frac (16247086386421601193974751043879819392708061603687) (113728991161149916895864971546519356393799993548125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH4 = N3.frac (13368583116978314292406964) (120316565255747945606401275) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120316565255747945606401275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16246998737307130985123567363788479484828570506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (13368583116978314292406964 : Int) * (16246998737307130985123567363788479484828570506875 : Int) = (12521302067172693026240013048558268498728116 : Int) * 1215318840967150965721225 * 120316565255747945606401275 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH4) = N3.frac (12521302067172693026240013048558268498728116) (16246998737307130985123567363788479484828570506875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16246998737307130985123567363788479484828570506875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113728991161149916895864971546519356393799993548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16246998737307130985123567363788479484828570506875 + (12521302067172693026240013048558268498728116 : Int) * 7) * (113728991161149916895864971546519356393799993548125 : Int) = (16247086386421601193974751043879819392708061603687 : Int) * 7 * 16246998737307130985123567363788479484828570506875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH4)) = N3.frac (16247086386421601193974751043879819392708061603687) (113728991161149916895864971546519356393799993548125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113728991161149916895864971546519356393799993548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113728991161149916895864971546519356393799993548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16247086386421601193974751043879819392708061603687 : Int) * 113728991161149916895864971546519356393799993548125 = (16247086386421601193974751043879819392708061603687 : Int) * 113728991161149916895864971546519356393799993548125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH4)) = q11EdgeS004G015082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 3 2 q11EdgeS004G015082P00LogH4 q11EdgeS004G015082P00LogH3 q11EdgeS004G015082P00LogH4_exact hBridge32
theorem q11EdgeS004G015082P00LogH2_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 2 4 = q11EdgeS004G015082P00LogH2 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH2 = N3.frac (3949076300113839800485262341983018172175804711526988261474167354373647136) (19745283674618867671426546043179267257741934768856537966740181148195921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH3 = N3.frac (16247086386421601193974751043879819392708061603687) (113728991161149916895864971546519356393799993548125) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113728991161149916895864971546519356393799993548125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (16247086386421601193974751043879819392708061603687 : Int) * (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) = (19565190066266199953133347164720627417757755680668126131124734462761 : Int) * 1215318840967150965721225 * 113728991161149916895864971546519356393799993548125 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH3) = N3.frac (19565190066266199953133347164720627417757755680668126131124734462761) (19745283674618867671426546043179267257741934768856537966740181148195921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19745283674618867671426546043179267257741934768856537966740181148195921875 + (19565190066266199953133347164720627417757755680668126131124734462761 : Int) * 5) * (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) = (3949076300113839800485262341983018172175804711526988261474167354373647136 : Int) * 5 * 19745283674618867671426546043179267257741934768856537966740181148195921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH3)) = N3.frac (3949076300113839800485262341983018172175804711526988261474167354373647136) (19745283674618867671426546043179267257741934768856537966740181148195921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3949076300113839800485262341983018172175804711526988261474167354373647136 : Int) * 19745283674618867671426546043179267257741934768856537966740181148195921875 = (3949076300113839800485262341983018172175804711526988261474167354373647136 : Int) * 19745283674618867671426546043179267257741934768856537966740181148195921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH3)) = q11EdgeS004G015082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 2 3 q11EdgeS004G015082P00LogH3 q11EdgeS004G015082P00LogH2 q11EdgeS004G015082P00LogH3_exact hBridge32
theorem q11EdgeS004G015082P00LogH1_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 1 5 = q11EdgeS004G015082P00LogH1 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH1 = N3.frac (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043) (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH2 = N3.frac (3949076300113839800485262341983018172175804711526988261474167354373647136) (19745283674618867671426546043179267257741934768856537966740181148195921875) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19745283674618867671426546043179267257741934768856537966740181148195921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (3949076300113839800485262341983018172175804711526988261474167354373647136 : Int) * (23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875 : Int) = (33289107100299214973178787831790203409058724069753457158083529593482964866027678751754753056 : Int) * 1215318840967150965721225 * 19745283674618867671426546043179267257741934768856537966740181148195921875 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH2) = N3.frac (33289107100299214973178787831790203409058724069753457158083529593482964866027678751754753056) (23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875 + (33289107100299214973178787831790203409058724069753457158083529593482964866027678751754753056 : Int) * 3) * (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 : Int) = (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043 : Int) * 3 * 23996815270005409874898787176257696764331279848952378808786215079175796562670305999078463129296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH2)) = N3.frac (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043) (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043 : Int) * 71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 = (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043 : Int) * 71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH2)) = q11EdgeS004G015082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 1 4 q11EdgeS004G015082P00LogH2 q11EdgeS004G015082P00LogH1 q11EdgeS004G015082P00LogH2_exact hBridge32
theorem q11EdgeS004G015082P00LogH0_exact : hsum (q11EdgeS004G015082P00LogY ^ 2) 0 6 = q11EdgeS004G015082P00LogH0 := by
  have hBridge1 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt2 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge6 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge8 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G015082P00LogH0 = N3.frac (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876) (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G015082P00LogH1 = N3.frac (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043) (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625) := rfl
  have hInt19 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8429593294852163721 : Int) * (23996915137326710772543706712621192134941507025124588069157689329764577011564904082114718393556043 : Int) * (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) = (67428078312915210237085848423745338710116141151470601948720625220108151616816084632171221401547146953698500674972001 : Int) * 1215318840967150965721225 * 71990445810016229624696361528773090292993839546857136426358645237527389688010917997235389387890625 := rfl
  have hBridge23 : ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH1) = N3.frac (67428078312915210237085848423745338710116141151470601948720625220108151616816084632171221401547146953698500674972001) (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 + (67428078312915210237085848423745338710116141151470601948720625220108151616816084632171221401547146953698500674972001 : Int) * 1) * (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) = (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876 : Int) * 1 * 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH1)) = N3.frac (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876) (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876 : Int) * 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 = (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876 : Int) * 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G015082P00LogY ^ 2) * q11EdgeS004G015082P00LogH1)) = q11EdgeS004G015082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 0 5 q11EdgeS004G015082P00LogH1 q11EdgeS004G015082P00LogH0 q11EdgeS004G015082P00LogH1_exact hBridge32
theorem q11EdgeS004G015082P00LogP0_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P00LogP0 := by
  have hBridge1 : q11EdgeS004G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G015082P00LogP1_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P00LogP1 := by
  have hBridge1 : q11EdgeS004G015082P00LogP1 = N3.frac (8429593294852163721) (1215318840967150965721225) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8429593294852163721 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP0 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8429593294852163721 : Int) * 1215318840967150965721225 = (8429593294852163721 : Int) * 1215318840967150965721225 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP0 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 0 q11EdgeS004G015082P00LogP0 q11EdgeS004G015082P00LogP1 q11EdgeS004G015082P00LogP0_exact hBridge19
theorem q11EdgeS004G015082P00LogP2_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P00LogP2 := by
  have hBridge1 : q11EdgeS004G015082P00LogP2 = N3.frac (71058043116616557612589556955388565841) (1476999885209739180465778851253498134984415500625) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP1 = N3.frac (8429593294852163721) (1215318840967150965721225) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1476999885209739180465778851253498134984415500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8429593294852163721 : Int) * (8429593294852163721 : Int) * (1476999885209739180465778851253498134984415500625 : Int) = (71058043116616557612589556955388565841 : Int) * 1215318840967150965721225 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP1 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (71058043116616557612589556955388565841) (1476999885209739180465778851253498134984415500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1476999885209739180465778851253498134984415500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1476999885209739180465778851253498134984415500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71058043116616557612589556955388565841 : Int) * 1476999885209739180465778851253498134984415500625 = (71058043116616557612589556955388565841 : Int) * 1476999885209739180465778851253498134984415500625 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP1 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 1 q11EdgeS004G015082P00LogP1 q11EdgeS004G015082P00LogP2 q11EdgeS004G015082P00LogP1_exact hBridge19
theorem q11EdgeS004G015082P00LogP3_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P00LogP3 := by
  have hBridge1 : q11EdgeS004G015082P00LogP3 = N3.frac (598990403801146880449683981950929705078416421521920054361) (1795025788601715242856958731198115205249266797168776178794561922563265625) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP2 = N3.frac (71058043116616557612589556955388565841) (1476999885209739180465778851253498134984415500625) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (1476999885209739180465778851253498134984415500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1795025788601715242856958731198115205249266797168776178794561922563265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71058043116616557612589556955388565841 : Int) * (8429593294852163721 : Int) * (1795025788601715242856958731198115205249266797168776178794561922563265625 : Int) = (598990403801146880449683981950929705078416421521920054361 : Int) * 1476999885209739180465778851253498134984415500625 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP2 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (598990403801146880449683981950929705078416421521920054361) (1795025788601715242856958731198115205249266797168776178794561922563265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1795025788601715242856958731198115205249266797168776178794561922563265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1795025788601715242856958731198115205249266797168776178794561922563265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (598990403801146880449683981950929705078416421521920054361 : Int) * 1795025788601715242856958731198115205249266797168776178794561922563265625 = (598990403801146880449683981950929705078416421521920054361 : Int) * 1795025788601715242856958731198115205249266797168776178794561922563265625 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP2 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 2 q11EdgeS004G015082P00LogP2 q11EdgeS004G015082P00LogP3 q11EdgeS004G015082P00LogP2_exact hBridge19
theorem q11EdgeS004G015082P00LogP4_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P00LogP4 := by
  have hBridge1 : q11EdgeS004G015082P00LogP4 = N3.frac (5049245491562937744294153668384318934327817907889710498797224931722792037281) (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP3 = N3.frac (598990403801146880449683981950929705078416421521920054361) (1795025788601715242856958731198115205249266797168776178794561922563265625) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (1795025788601715242856958731198115205249266797168776178794561922563265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (598990403801146880449683981950929705078416421521920054361 : Int) * (8429593294852163721 : Int) * (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 : Int) = (5049245491562937744294153668384318934327817907889710498797224931722792037281 : Int) * 1795025788601715242856958731198115205249266797168776178794561922563265625 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP3 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (5049245491562937744294153668384318934327817907889710498797224931722792037281) (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5049245491562937744294153668384318934327817907889710498797224931722792037281 : Int) * 2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 = (5049245491562937744294153668384318934327817907889710498797224931722792037281 : Int) * 2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP3 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 3 q11EdgeS004G015082P00LogP3 q11EdgeS004G015082P00LogP4 q11EdgeS004G015082P00LogP3_exact hBridge19
theorem q11EdgeS004G015082P00LogP5_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P00LogP5 := by
  have hBridge1 : q11EdgeS004G015082P00LogP5 = N3.frac (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601) (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP4 = N3.frac (5049245491562937744294153668384318934327817907889710498797224931722792037281) (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5049245491562937744294153668384318934327817907889710498797224931722792037281 : Int) * (8429593294852163721 : Int) * (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 : Int) = (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601 : Int) * 2181528660909582715899889743296154251302843622632034437162383189015981505697300545370769375390625 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP4 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601) (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601 : Int) * 2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 = (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601 : Int) * 2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP4 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 4 q11EdgeS004G015082P00LogP4 q11EdgeS004G015082P00LogP5 q11EdgeS004G015082P00LogP4_exact hBridge19
theorem q11EdgeS004G015082P00LogP6_exact : (q11EdgeS004G015082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P00LogP6 := by
  have hBridge1 : q11EdgeS004G015082P00LogP6 = N3.frac (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321) (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625) := rfl
  have hBridge2 : q11EdgeS004G015082P00LogP5 = N3.frac (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601) (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625) := rfl
  have hBridge3 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hInt4 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge8 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge10 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge9.trans hBridge8
  have hInt11 : (2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42563085939741457414574231660287007212163181515127761254460213306527864846711380996612547682601 : Int) * (8429593294852163721 : Int) * (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 : Int) = (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321 : Int) * 2651252883713254962318737268844992964051816245203728405780801766458023184864520419086719289004160391911523363469228515625 * 1215318840967150965721225 := rfl
  have hBridge15 : (q11EdgeS004G015082P00LogP5 * (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321) (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321 : Int) * 3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 = (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321 : Int) * 3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 := rfl
  have hBridge19 : (q11EdgeS004G015082P00LogP5 * (q11EdgeS004G015082P00LogY ^ 2)) = q11EdgeS004G015082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00LogY ^ 2) 5 q11EdgeS004G015082P00LogP5 q11EdgeS004G015082P00LogP6 q11EdgeS004G015082P00LogP5_exact hBridge19
def q11EdgeS004G015082P00LogPositive : QI := ⟨((1530038242381 : Rat) / 1099511627776), ((1530038242383 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P00LogPositive_exact : logPos q11EdgeS004G015082P00LogArgument q11EdgeS004G015082P00LogK = q11EdgeS004G015082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G015082P00LogArgument q11EdgeS004G015082P00LogK q11EdgeS004G015082P00LogDown q11EdgeS004G015082P00LogUp q11EdgeS004G015082P00LogY q11EdgeS004G015082P00LogH0 q11EdgeS004G015082P00LogP6 q11EdgeS004G015082P00LogPositive
    q11EdgeS004G015082P00LogDown_exact q11EdgeS004G015082P00LogUp_exact q11EdgeS004G015082P00LogY_exact q11EdgeS004G015082P00LogH0_exact q11EdgeS004G015082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00LogDown = N3.frac (552659190077) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G015082P00LogUp = N3.frac (1105318380155) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G015082P00LogY = N3.frac (2903376189) (1102415003965) := rfl
  have hBridge7 : q11EdgeS004G015082P00LogH0 = N3.frac (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876) (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875) := rfl
  have hBridge8 : q11EdgeS004G015082P00LogP6 = N3.frac (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321) (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (552659190077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552659190076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G015082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1102415003965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102415003964 rfl
  have hInt15 : (0 : Int) * 1102415003965 ≤ (2903376189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2903376189 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G015082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2903376189 : Int) * (29163849148924117500716347043143346349908688813382163934190768151663475141661341426038544350267165858173710696662188643876 : Int) * (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) = (84673625198574197719418032448122947506104949424984439323824039235159274467292940598159614262786165141135302662463600285255779068564 : Int) * 1102415003965 * 29163781720845804585506109957294922604569978697241012463588819431038255033509724609953912179045764311026756998161513671875 := rfl
  have hBridge21 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0) = N3.frac (84673625198574197719418032448122947506104949424984439323824039235159274467292940598159614262786165141135302662463600285255779068564) (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (84673625198574197719418032448122947506104949424984439323824039235159274467292940598159614262786165141135302662463600285255779068564 : Int) * (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) = (169347250397148395438836064896245895012209898849968878647648078470318548934585881196319228525572330282270605324927200570511558137128 : Int) * 1 * 32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) = N3.frac (169347250397148395438836064896245895012209898849968878647648078470318548934585881196319228525572330282270605324927200570511558137128) (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3552110766655341563358241636951590485282318478177674678938124895942167741425270079638852651862221980296787669563315111158309011704863017650066308585205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2903376189 : Int) * (358789503845860995207334383197124458993326574127496549042960532499517299153721094100482833704630667106189195118321 : Int) * (3552110766655341563358241636951590485282318478177674678938124895942167741425270079638852651862221980296787669563315111158309011704863017650066308585205078125 : Int) = (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 1102415003965 * 3222117581745209700283908668991162686222845686337805211838307017777588672085495022128567634803999680972164687988354769559995419510330664306640625 := rfl
  have hBridge31 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) = N3.frac (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669) (3552110766655341563358241636951590485282318478177674678938124895942167741425270079638852651862221980296787669563315111158309011704863017650066308585205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1102415003965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (2903376189 : Int) * (2903376189 : Int) * (1215318840967150965721225 : Int) = (8429593294852163721 : Int) * 1102415003965 * 1102415003965 := rfl
  have hBridge36 : (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) = N3.frac (8429593294852163721) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G015082P00LogY ^ 2) = (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogY) := pow_two q11EdgeS004G015082P00LogY
  have hBridge38 : (q11EdgeS004G015082P00LogY ^ 2) = N3.frac (8429593294852163721) (1215318840967150965721225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1215318840967150965721225 - (8429593294852163721 : Int) * 1) * (1215318840967150965721225 : Int) = (1215310411373856113557504 : Int) * 1 * 1215318840967150965721225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2)) = N3.frac (1215310411373856113557504) (1215318840967150965721225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3552110766655341563358241636951590485282318478177674678938124895942167741425270079638852651862221980296787669563315111158309011704863017650066308585205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1215318840967150965721225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3552086128800573063660707591056658119859418744510316638622297336436042197974369527456484190097353575570302678789590731616433808691851682175883673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1215310411373856113557504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 1215318840967150965721225 * (3552086128800573063660707591056658119859418744510316638622297336436042197974369527456484190097353575570302678789590731616433808691851682175883673600000000000 : Int) = (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 3552110766655341563358241636951590485282318478177674678938124895942167741425270079638852651862221980296787669563315111158309011704863017650066308585205078125 * (1215310411373856113557504 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))) = N3.frac (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669) (3552086128800573063660707591056658119859418744510316638622297336436042197974369527456484190097353575570302678789590731616433808691851682175883673600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3552086128800573063660707591056658119859418744510316638622297336436042197974369527456484190097353575570302678789590731616433808691851682175883673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * (1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 : Int) = (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 1 * 3552086128800573063660707591056658119859418744510316638622297336436042197974369527456484190097353575570302678789590731616433808691851682175883673600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2)))) = N3.frac (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669) (1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G015082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G015082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G015082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1105318380155 : Int) * 549755813888 - (552659190077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1105318380154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (552659190077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1105318380154 : Int) = (1 : Int) * 1099511627776 * (552659190077 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) / q11EdgeS004G015082P00LogDown) = N3.frac (1) (1105318380154) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((169347250397148395438836064896245895012209898849968878647648078470318548934585881196319228525572330282270605324927200570511558137128 : Int) * 1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 - (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375) * (19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000 : Int) = (102904738272594917281944879139509176560779759993369251516341265648554653924375476267511086184460263808904069984700369133964012497390167558915343695053058897 : Int) * 32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 * 1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) = N3.frac (102904738272594917281944879139509176560779759993369251516341265648554653924375476267511086184460263808904069984700369133964012497390167558915343695053058897) (19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G015082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((102904738272594917281944879139509176560779759993369251516341265648554653924375476267511086184460263808904069984700369133964012497390167558915343695053058897 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000) * (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Int) = (265490313246082837543788094233815419835793079229334423984065417111565524939328823156032713267860924501664477016697909869840879960491457461843077301824769420115790793 : Int) * 19536473708403151850133891750811619659226803094806741512422635350398232088859032401010663045535444665636664733342749023890385947805184251967360204800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogK : Rat) * L2.lo)) = N3.frac (265490313246082837543788094233815419835793079229334423984065417111565524939328823156032713267860924501664477016697909869840879960491457461843077301824769420115790793) (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((169347250397148395438836064896245895012209898849968878647648078470318548934585881196319228525572330282270605324927200570511558137128 : Int) * 1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 + (1041700902329196739688817766335532847510731285222716930671002348125859180356503675358370232781271337915295243635608229058669 : Int) * 32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375) * (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) = (20580947654518983456388975827906418796126200464328481101440129474239978002530075207997169647223806542174382613111650655817040093364860810855065415218469923 : Int) * 32150590541420622185284333390103008083791381192638916289607882791197706966833304263748400173329998052857017809349316592290479833984375 * 1776043064400286531830353795528329059929709372255158319311148668218021098987184763728242095048676787785151339394795365808216904345925841087941836800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) = N3.frac (20580947654518983456388975827906418796126200464328481101440129474239978002530075207997169647223806542174382613111650655817040093364860810855065415218469923) (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1105318380154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20580947654518983456388975827906418796126200464328481101440129474239978002530075207997169647223806542174382613111650655817040093364860810855065415218469923 : Int) * 1105318380154 + (1 : Int) * 3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000) * (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) = (20580947658053978270404681572950086364040523146980835915111902182099114546581156119171323848732075012363773283262423669711308965143107892304291655218469923 : Int) * 3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 * 1105318380154 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) / q11EdgeS004G015082P00LogDown)) = N3.frac (20580947658053978270404681572950086364040523146980835915111902182099114546581156119171323848732075012363773283262423669711308965143107892304291655218469923) (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G015082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20580947658053978270404681572950086364040523146980835915111902182099114546581156119171323848732075012363773283262423669711308965143107892304291655218469923 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000) * (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Int) = (265490313246255444712822776618015103028758808128193390462362993785897110894732881505926678084627703564700962588208482511890351267083360488702324240073301248454997047 : Int) * 3907294741680630370026778350162323931845360618961348302484527070079646417771806480202132609107088933127332946668549804778077189561036850393472040960000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) / q11EdgeS004G015082P00LogDown)) + ((q11EdgeS004G015082P00LogK : Rat) * L2.hi)) = N3.frac (265490313246255444712822776618015103028758808128193390462362993785897110894732881505926678084627703564700962588208482511890351267083360488702324240073301248454997047) (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1530038242381 : Int) * 190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 ≤ (265490313246082837543788094233815419835793079229334423984065417111565524939328823156032713267860924501664477016697909869840879960491457461843077301824769420115790793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103491892613779829060125579875007712145221751360255479763342904073129995857434513607102978159304486701941211843636371878484503048117853396621768227380733212903866368 rfl
  have hInt114 : (265490313246082837543788094233815419835793079229334423984065417111565524939328823156032713267860924501664477016697909869840879960491457461843077301824769420115790793 : Int) * 1099511627776 < ((1530038242381 : Int)+1) * 190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87293983444844700726338206754012011089414997612466605318909394270602739385329474684016778144752590110916842192913911557945047223417149063996983772619266787096133631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogK : Rat) * L2.lo))) = N3.frac (1530038242381) 1099511627776 := root129_rdn_cert (1530038242381 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1530038242383 : Int)-1) * 190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 < (265490313246255444712822776618015103028758808128193390462362993785897110894732881505926678084627703564700962588208482511890351267083360488702324240073301248454997047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102489605946286110124208083767245683477331303993520101191581316327373600703068337997698046815049773899010534660793269473123808780134900847190401246766808228243177471 rfl
  have hInt118 : (265490313246255444712822776618015103028758808128193390462362993785897110894732881505926678084627703564700962588208482511890351267083360488702324240073301248454997047 : Int) * 1099511627776 ≤ (1530038242383 : Int) * 190785876058624529786463786629019723234636748972722085082252298343732735242763988291119756304057076812858054036550283436429550271535002460618752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88296270112338419662255702861774039757305444979201983890670982016359134539695650293421709489007302913847519375757013963305741491400101613428350753233191771756822528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) / q11EdgeS004G015082P00LogDown)) + ((q11EdgeS004G015082P00LogK : Rat) * L2.hi))) = N3.frac (1530038242383) 1099511627776 := root129_rup_cert (1530038242383 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G015082P00LogPositive.lo = N3.frac (1530038242381) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G015082P00LogPositive.hi = N3.frac (1530038242383) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1530038242381 : Int) * 1099511627776 = (1530038242381 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogK : Rat) * L2.lo))) = q11EdgeS004G015082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1530038242383 : Int) * 1099511627776 = (1530038242383 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G015082P00LogY * q11EdgeS004G015082P00LogP6) / ((1 : Rat) - (q11EdgeS004G015082P00LogY ^ 2))))) + ((q11EdgeS004G015082P00LogUp - q11EdgeS004G015082P00LogDown) / q11EdgeS004G015082P00LogDown)) + ((q11EdgeS004G015082P00LogK : Rat) * L2.hi))) = q11EdgeS004G015082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G015082P00LogValue : QI := ⟨((1530038242381 : Rat) / 1099511627776), ((1530038242383 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G015082P00LogValue_exact : logI q11EdgeS004G015082P00LogArgument = q11EdgeS004G015082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G015082P00LogArgument q11EdgeS004G015082P00LogK q11EdgeS004G015082P00LogPositive q11EdgeS004G015082P00LogValue q11EdgeS004G015082P00LogK_exact q11EdgeS004G015082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00LogArgument = N3.frac (121458330387042342677792165792934670401) (30205063298621724447301626660025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30205063298621724447301626660025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30205063298621724447301626660024999999 rfl
  have hInt7 : (0 : Int) * 30205063298621724447301626660025000000 < (121458330387042342677792165792934670401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121458330387042342677792165792934670400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G015082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P00LogPositive.lo = N3.frac (1530038242381) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G015082P00LogPositive.hi = N3.frac (1530038242383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G015082P00LogValue.lo = N3.frac (1530038242381) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G015082P00LogValue.hi = N3.frac (1530038242383) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1530038242381 : Int) * 1099511627776 = (1530038242381 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G015082P00LogPositive.lo = q11EdgeS004G015082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1530038242383 : Int) * 1099511627776 = (1530038242383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G015082P00LogPositive.hi = q11EdgeS004G015082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G015082P00AtanMagnitude : Rat := ((3427977974669394933 : Rat) / 1320733526562500000)
def q11EdgeS004G015082P00AtanReduced : Rat := ((1320733526562500000 : Rat) / 3427977974669394933)
def q11EdgeS004G015082P00AtanRatio : Rat := ((-786510921544394933 : Rat) / 8176689475901289866)
def q11EdgeS004G015082P00AtanDown : Rat := ((-105761372761 : Rat) / 1099511627776)
def q11EdgeS004G015082P00AtanUp : Rat := ((-13220171595 : Rat) / 137438953472)
def q11EdgeS004G015082P00AtanIndex : Nat := 2
theorem q11EdgeS004G015082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G015082P00AtanArgument = q11EdgeS004G015082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G015082P00AtanArgument = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (0 : Int) * 1320733526562500000 ≤ (3427977974669394933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3427977974669394933 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G015082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G015082P00AtanMagnitude = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3427977974669394933 : Int) * 1320733526562500000 = (3427977974669394933 : Int) * 1320733526562500000 := rfl
  have hBridge11 : q11EdgeS004G015082P00AtanArgument = q11EdgeS004G015082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G015082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G015082P00AtanMagnitude = q11EdgeS004G015082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G015082P00AtanMagnitude = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt5 : (1 : Int) * 1320733526562500000 < (3427977974669394933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107244448106894932 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1320733526562500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1320733526562500000 * (3427977974669394933 : Int) = (1320733526562500000 : Int) * 1 * (3427977974669394933 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G015082P00AtanMagnitude) = N3.frac (1320733526562500000) (3427977974669394933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G015082P00AtanReduced = N3.frac (1320733526562500000) (3427977974669394933) := rfl
  have hInt14 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1320733526562500000 : Int) * 3427977974669394933 = (1320733526562500000 : Int) * 3427977974669394933 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G015082P00AtanMagnitude) = q11EdgeS004G015082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G015082P00AtanIndex_exact : atIdx q11EdgeS004G015082P00AtanReduced = q11EdgeS004G015082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G015082P00AtanReduced = N3.frac (1320733526562500000) (3427977974669394933) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3427977974669394933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427977974669394932 rfl
  have hInt12 : (1 : Int) * 3427977974669394933 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7137890237830605067 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3427977974669394933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427977974669394932 rfl
  have hInt24 : (3 : Int) * 3427977974669394933 ≤ (1320733526562500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281934288491815201 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G015082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3427977974669394933 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3427977974669394932 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1320733526562500000 : Int) * 8 < (5 : Int) * 3427977974669394933 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6574021660846974664 rfl
  have hBridge37 : q11EdgeS004G015082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G015082P00AtanIndex]
theorem q11EdgeS004G015082P00AtanRatio_exact : (q11EdgeS004G015082P00AtanReduced - (q11EdgeS004G015082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G015082P00AtanReduced * ((q11EdgeS004G015082P00AtanIndex : Rat) / 4)) = q11EdgeS004G015082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G015082P00AtanReduced = N3.frac (1320733526562500000) (3427977974669394933) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G015082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G015082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G015082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6855955949338789866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1320733526562500000 : Int) * 2 - (1 : Int) * 3427977974669394933) * (6855955949338789866 : Int) = (-786510921544394933 : Int) * 3427977974669394933 * 2 := rfl
  have hBridge16 : (q11EdgeS004G015082P00AtanReduced - ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-786510921544394933) (6855955949338789866) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1320733526562500000 : Int) * (1 : Int) * (3427977974669394933 : Int) = (660366763281250000 : Int) * 3427977974669394933 * 2 := rfl
  have hBridge22 : (q11EdgeS004G015082P00AtanReduced * ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (660366763281250000) (3427977974669394933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3427977974669394933 + (660366763281250000 : Int) * 1) * (3427977974669394933 : Int) = (4088344737950644933 : Int) * 1 * 3427977974669394933 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G015082P00AtanReduced * ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4088344737950644933) (3427977974669394933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6855955949338789866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3427977974669394933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8176689475901289866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4088344737950644933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-786510921544394933 : Int) * 3427977974669394933 * (8176689475901289866 : Int) = (-786510921544394933 : Int) * 6855955949338789866 * (4088344737950644933 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G015082P00AtanReduced - ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P00AtanReduced * ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-786510921544394933) (8176689475901289866) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G015082P00AtanRatio = N3.frac (-786510921544394933) (8176689475901289866) := rfl
  have hInt35 : (8176689475901289866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8176689475901289866 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-786510921544394933 : Int) * 8176689475901289866 = (-786510921544394933 : Int) * 8176689475901289866 := rfl
  have hBridge38 : ((q11EdgeS004G015082P00AtanReduced - ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G015082P00AtanReduced * ((q11EdgeS004G015082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G015082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G015082P00AtanDown_exact : rdn q11EdgeS004G015082P00AtanRatio = q11EdgeS004G015082P00AtanDown := by
  have hBridge1 : q11EdgeS004G015082P00AtanRatio = N3.frac (-786510921544394933) (8176689475901289866) := rfl
  have hInt2 : 0 < (8176689475901289866 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105761372761 : Int) * 8176689475901289866 ≤ (-786510921544394933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 862543326901281018 rfl
  have hInt4 : (-786510921544394933 : Int) * 1099511627776 < ((-105761372761 : Int)+1) * 8176689475901289866 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7314146149000008847 rfl
  have hBridge5 : (rdn q11EdgeS004G015082P00AtanRatio) = N3.frac (-105761372761) 1099511627776 := root129_rdn_cert (-105761372761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105761372761 : Int) * 1099511627776 = (-105761372761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G015082P00AtanRatio) = q11EdgeS004G015082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G015082P00AtanUp_exact : rup q11EdgeS004G015082P00AtanRatio = q11EdgeS004G015082P00AtanUp := by
  have hBridge1 : q11EdgeS004G015082P00AtanRatio = N3.frac (-786510921544394933) (8176689475901289866) := rfl
  have hInt2 : 0 < (8176689475901289866 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105761372760 : Int)-1) * 8176689475901289866 < (-786510921544394933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862543326901281017 rfl
  have hInt4 : (-786510921544394933 : Int) * 1099511627776 ≤ (-105761372760 : Int) * 8176689475901289866 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7314146149000008848 rfl
  have hBridge5 : (rup q11EdgeS004G015082P00AtanRatio) = N3.frac (-105761372760) 1099511627776 := root129_rup_cert (-105761372760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G015082P00AtanUp = N3.frac (-13220171595) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105761372760 : Int) * 137438953472 = (-13220171595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G015082P00AtanRatio) = q11EdgeS004G015082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G015082P00AtanH0 : Rat := ((810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G015082P00AtanH1 : Rat := ((223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G015082P00AtanH2 : Rat := ((110580977820086548887835010600440084939513917261837308610641626259792924063 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G015082P00AtanH3 : Rat := ((13059574494731584358531235460077757270701233341565 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G015082P00AtanH4 : Rat := ((1199774073095118198809077 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G015082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G015082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G015082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G015082P00AtanP1 : Rat := ((11185467968291192763121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G015082P00AtanP2 : Rat := ((125114693669668303672891507641550042817660641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G015082P00AtanP3 : Rat := ((1399466398404639677274732909237847420859770007595317950430078020561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G015082P00AtanP4 : Rat := ((15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G015082P00AtanP5 : Rat := ((175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G015082P00AtanP6 : Rat := ((1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G015082P00AtanH6_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 6 0 = q11EdgeS004G015082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G015082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G015082P00AtanH5_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 5 1 = q11EdgeS004G015082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11185467968291192763121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH6)) = q11EdgeS004G015082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 5 0 q11EdgeS004G015082P00AtanH6 q11EdgeS004G015082P00AtanH5 q11EdgeS004G015082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4e6528c74ee7dd98 : q11EdgeS004G015082P00AtanH4 = N3.frac (1199774073095118198809077) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanH4_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 4 2 = q11EdgeS004G015082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH4 = N3.frac (1199774073095118198809077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e6528c74ee7dd98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-11185467968291192763121 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1016860724390108433011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH5) = N3.frac (-1016860724390108433011) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1016860724390108433011 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1199774073095118198809077 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH5)) = N3.frac (1199774073095118198809077) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1199774073095118198809077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1199774073095118198809077 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH5)) = q11EdgeS004G015082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 4 1 q11EdgeS004G015082P00AtanH5 q11EdgeS004G015082P00AtanH4 q11EdgeS004G015082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_594f717ed29c4a4c : q11EdgeS004G015082P00AtanH3 = N3.frac (13059574494731584358531235460077757270701233341565) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanH3_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 3 3 = q11EdgeS004G015082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH3 = N3.frac (13059574494731584358531235460077757270701233341565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_594f717ed29c4a4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH4 = N3.frac (1199774073095118198809077) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e6528c74ee7dd98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-11185467968291192763121 : Int) * (1199774073095118198809077 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-13420034463791700757418290624112843743165649317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH4) = N3.frac (-13420034463791700757418290624112843743165649317) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-13420034463791700757418290624112843743165649317 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13059574494731584358531235460077757270701233341565 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH4)) = N3.frac (13059574494731584358531235460077757270701233341565) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13059574494731584358531235460077757270701233341565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13059574494731584358531235460077757270701233341565 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH4)) = q11EdgeS004G015082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 3 2 q11EdgeS004G015082P00AtanH4 q11EdgeS004G015082P00AtanH3 q11EdgeS004G015082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fe4327fc0a6ea05 : q11EdgeS004G015082P00AtanH2 = N3.frac (110580977820086548887835010600440084939513917261837308610641626259792924063) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanH2_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 2 4 = q11EdgeS004G015082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH2 = N3.frac (110580977820086548887835010600440084939513917261837308610641626259792924063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fe4327fc0a6ea05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH3 = N3.frac (13059574494731584358531235460077757270701233341565) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_594f717ed29c4a4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-11185467968291192763121 : Int) * (13059574494731584358531235460077757270701233341565 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-146077452190332775182546389272756311523513648265337150203912884328424365 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH3) = N3.frac (-146077452190332775182546389272756311523513648265337150203912884328424365) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-146077452190332775182546389272756311523513648265337150203912884328424365 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110580977820086548887835010600440084939513917261837308610641626259792924063 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH3)) = N3.frac (110580977820086548887835010600440084939513917261837308610641626259792924063) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110580977820086548887835010600440084939513917261837308610641626259792924063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110580977820086548887835010600440084939513917261837308610641626259792924063 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH3)) = q11EdgeS004G015082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 2 3 q11EdgeS004G015082P00AtanH3 q11EdgeS004G015082P00AtanH2 q11EdgeS004G015082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c8a0c31848fc322 : q11EdgeS004G015082P00AtanH1 = N3.frac (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanH1_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 1 5 = q11EdgeS004G015082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH1 = N3.frac (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c8a0c31848fc322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH2 = N3.frac (110580977820086548887835010600440084939513917261837308610641626259792924063) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fe4327fc0a6ea05
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11185467968291192763121 : Int) * (110580977820086548887835010600440084939513917261837308610641626259792924063 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1236899985308896940052597553326176743034436612654628480013771478795840139115033008127189099880623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH2) = N3.frac (-1236899985308896940052597553326176743034436612654628480013771478795840139115033008127189099880623) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1236899985308896940052597553326176743034436612654628480013771478795840139115033008127189099880623 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH2)) = N3.frac (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH2)) = q11EdgeS004G015082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 1 4 q11EdgeS004G015082P00AtanH2 q11EdgeS004G015082P00AtanH1 q11EdgeS004G015082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2068f8d612ce5288 : q11EdgeS004G015082P00AtanH0 = N3.frac (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanH0_exact : hsum (-q11EdgeS004G015082P00AtanDown ^ 2) 0 6 = q11EdgeS004G015082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge8 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (-11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G015082P00AtanH0 = N3.frac (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2068f8d612ce5288
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G015082P00AtanH1 = N3.frac (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c8a0c31848fc322
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-11185467968291192763121 : Int) * (223041738786386661711424681594476795290249538234793912364425597342537231067852224744283830028459857 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2494826224787099339244113084822868207205352802684963412061865637997603137951069865458188106641889354963628513827858533697 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH1) = N3.frac (-2494826224787099339244113084822868207205352802684963412061865637997603137951069865458188106641889354963628513827858533697) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2494826224787099339244113084822868207205352802684963412061865637997603137951069865458188106641889354963628513827858533697 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH1)) = N3.frac (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G015082P00AtanDown ^ 2)) * q11EdgeS004G015082P00AtanH1)) = q11EdgeS004G015082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G015082P00AtanDown ^ 2) 0 5 q11EdgeS004G015082P00AtanH1 q11EdgeS004G015082P00AtanH0 q11EdgeS004G015082P00AtanH1_exact hBridge33
theorem q11EdgeS004G015082P00AtanP0_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G015082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G015082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9d00d7398b31e7e : q11EdgeS004G015082P00AtanP1 = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP1_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G015082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP1 = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9d00d7398b31e7e
  have hBridge2 : q11EdgeS004G015082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP0 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11185467968291192763121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11185467968291192763121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP0 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 0 q11EdgeS004G015082P00AtanP0 q11EdgeS004G015082P00AtanP1 q11EdgeS004G015082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a9d2311128b9195 : q11EdgeS004G015082P00AtanP2 = N3.frac (125114693669668303672891507641550042817660641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP2_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G015082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP2 = N3.frac (125114693669668303672891507641550042817660641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9d2311128b9195
  have hBridge2 : q11EdgeS004G015082P00AtanP1 = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9d00d7398b31e7e
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11185467968291192763121 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (125114693669668303672891507641550042817660641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP1 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (125114693669668303672891507641550042817660641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125114693669668303672891507641550042817660641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (125114693669668303672891507641550042817660641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP1 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 1 q11EdgeS004G015082P00AtanP1 q11EdgeS004G015082P00AtanP2 q11EdgeS004G015082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25d293a0047ee121 : q11EdgeS004G015082P00AtanP3 = N3.frac (1399466398404639677274732909237847420859770007595317950430078020561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP3_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G015082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP3 = N3.frac (1399466398404639677274732909237847420859770007595317950430078020561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25d293a0047ee121
  have hBridge2 : q11EdgeS004G015082P00AtanP2 = N3.frac (125114693669668303672891507641550042817660641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9d2311128b9195
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125114693669668303672891507641550042817660641 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1399466398404639677274732909237847420859770007595317950430078020561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP2 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (1399466398404639677274732909237847420859770007595317950430078020561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1399466398404639677274732909237847420859770007595317950430078020561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1399466398404639677274732909237847420859770007595317950430078020561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP2 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 2 q11EdgeS004G015082P00AtanP2 q11EdgeS004G015082P00AtanP3 q11EdgeS004G015082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a974ebfc2034e6fb : q11EdgeS004G015082P00AtanP4 = N3.frac (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP4_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G015082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP4 = N3.frac (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a974ebfc2034e6fb
  have hBridge2 : q11EdgeS004G015082P00AtanP3 = N3.frac (1399466398404639677274732909237847420859770007595317950430078020561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_25d293a0047ee121
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1399466398404639677274732909237847420859770007595317950430078020561 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP3 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP3 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 3 q11EdgeS004G015082P00AtanP3 q11EdgeS004G015082P00AtanP4 q11EdgeS004G015082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_307a3b4c0021deb5 : q11EdgeS004G015082P00AtanP5 = N3.frac (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP5_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G015082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP5 = N3.frac (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_307a3b4c0021deb5
  have hBridge2 : q11EdgeS004G015082P00AtanP4 = N3.frac (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a974ebfc2034e6fb
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15653686572054937900184823745887412806176612136474905443291293313494175819162767840530881 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP4 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP4 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 4 q11EdgeS004G015082P00AtanP4 q11EdgeS004G015082P00AtanP5 q11EdgeS004G015082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9453a7ea2b69a3d6 : q11EdgeS004G015082P00AtanP6 = N3.frac (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanP6_exact : (q11EdgeS004G015082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G015082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G015082P00AtanP6 = N3.frac (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9453a7ea2b69a3d6
  have hBridge2 : q11EdgeS004G015082P00AtanP5 = N3.frac (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_307a3b4c0021deb5
  have hBridge3 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105761372761 : Int) * (-105761372761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11185467968291192763121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G015082P00AtanDown ^ 2) = (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanDown) := pow_two q11EdgeS004G015082P00AtanDown
  have hBridge10 : (q11EdgeS004G015082P00AtanDown ^ 2) = N3.frac (11185467968291192763121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175093809737390472064693299319516312201036816898504627375310432716090880852243340990601291528650233533918439601 : Int) * (11185467968291192763121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G015082P00AtanP5 * (q11EdgeS004G015082P00AtanDown ^ 2)) = N3.frac (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G015082P00AtanP5 * (q11EdgeS004G015082P00AtanDown ^ 2)) = q11EdgeS004G015082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G015082P00AtanDown ^ 2) 5 q11EdgeS004G015082P00AtanP5 q11EdgeS004G015082P00AtanP6 q11EdgeS004G015082P00AtanP5_exact hBridge19
def q11EdgeS004G015082P00AtanSeries : QI := ⟨((-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339 : Rat) / (4095 * 2 ^ 520)), ((-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G015082P00AtanShifted : QI := ⟨((492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133 : Rat) / (390529632568359375 * 2 ^ 520)), ((98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G015082P00AtanPositive : QI := ⟨((322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Rat) / (78105926513671875 * 2 ^ 520)), ((1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G015082P00AtanValue : QI := ⟨((1322759878297 : Rat) / 1099511627776), ((1322759878299 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_64388a4a8938e815 : q11EdgeS004G015082P00AtanSeries.lo = N3.frac (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04f2728854cfef32 : q11EdgeS004G015082P00AtanSeries.hi = N3.frac (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanSeries_exact : atser q11EdgeS004G015082P00AtanRatio = q11EdgeS004G015082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G015082P00AtanRatio q11EdgeS004G015082P00AtanDown q11EdgeS004G015082P00AtanUp q11EdgeS004G015082P00AtanH0 q11EdgeS004G015082P00AtanP6 q11EdgeS004G015082P00AtanSeries
    q11EdgeS004G015082P00AtanDown_exact q11EdgeS004G015082P00AtanUp_exact q11EdgeS004G015082P00AtanH0_exact q11EdgeS004G015082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00AtanDown = N3.frac (-105761372761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G015082P00AtanUp = N3.frac (-13220171595) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G015082P00AtanH0 = N3.frac (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2068f8d612ce5288
  have hBridge7 : q11EdgeS004G015082P00AtanP6 = N3.frac (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9453a7ea2b69a3d6
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-105761372761 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105761372760 rfl
  have hBridge11 : q11EdgeS004G015082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-105761372761 : Int) * (810913885372589106402370426096125872206651971938520443129595831672306397797353906442880098176601527547345870657587601879743 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-85763365707961221853908990288354770388423968827985572360648086184766606938051095838744961617683830563096856702811214555415563717880423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) = N3.frac (-85763365707961221853908990288354770388423968827985572360648086184766606938051095838744961617683830563096856702811214555415563717880423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G015082P00AtanDown) = N3.frac (105761372761) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-105761372761) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (105761372761 : Int) * (1958506200263653667450839110231302511074448755797956612560036867060474928747409092104787665247672732840823059119831843669667938754721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) = N3.frac (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat)) = N3.frac (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-85763365707961221853908990288354770388423968827985572360648086184766606938051095838744961617683830563096856702811214555415563717880423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) - (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat))) = N3.frac (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-85763365707961221853908990288354770388423968827985572360648086184766606938051095838744961617683830563096856702811214555415563717880423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (207134304300813992003072927779410353804300105484540349303066913589085491268949647803055030337014001285713854033616876185985629019728565829554681 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1347860113358215373950260461463772129722870759081046430821124297747270494164968121870879310527329611310465744881888677636874847041061339937452075564644548977309 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) + (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat))) = N3.frac (-1347860113358215373950260461463772129722870759081046430821124297747270494164968121870879310527329611310465744881888677636874847041061339937452075564644548977309) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13220171595 : Int) * 1099511627776 - (-105761372761 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G015082P00AtanUp - q11EdgeS004G015082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1347860113358215373950260461463772129722870759081046430821124297747270494164968121870879310527329611310465744881888677636874847041061339937452075564644548977309 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) + (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P00AtanUp - q11EdgeS004G015082P00AtanDown)) = N3.frac (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G015082P00AtanSeries.lo = N3.frac (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64388a4a8938e815
  have hBridge53 : q11EdgeS004G015082P00AtanSeries.hi = N3.frac (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04f2728854cfef32
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) - (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat))) = q11EdgeS004G015082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G015082P00AtanDown * q11EdgeS004G015082P00AtanH0) + (((-q11EdgeS004G015082P00AtanDown) * q11EdgeS004G015082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G015082P00AtanUp - q11EdgeS004G015082P00AtanDown)) = q11EdgeS004G015082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5c1af74b6f444938 : q11EdgeS004G015082P00AtanShifted.lo = N3.frac (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b6aa8f44326bf33 : q11EdgeS004G015082P00AtanShifted.hi = N3.frac (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanShifted_exact : atanS q11EdgeS004G015082P00AtanReduced = q11EdgeS004G015082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G015082P00AtanReduced q11EdgeS004G015082P00AtanRatio q11EdgeS004G015082P00AtanIndex q11EdgeS004G015082P00AtanSeries q11EdgeS004G015082P00AtanShifted
    q11EdgeS004G015082P00AtanIndex_exact q11EdgeS004G015082P00AtanRatio_exact q11EdgeS004G015082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G015082P00AtanSeries.lo = N3.frac (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64388a4a8938e815
  have hBridge9 : q11EdgeS004G015082P00AtanSeries.hi = N3.frac (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04f2728854cfef32
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1347860113358345868561969974278734065667371787603943139887579558167331426320529245730378748805445535979578063702698677364916025673058510883734504561117168426339 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G015082P00AtanSeries.lo) = N3.frac (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-1347860113345431813636716473276264489066867743059005921426911240884502246415302224600412370312936957818420745259989186353932686920304480477045390036315290706589 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G015082P00AtanSeries.hi) = N3.frac (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G015082P00AtanShifted.lo = N3.frac (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c1af74b6f444938
  have hBridge21 : q11EdgeS004G015082P00AtanShifted.hi = N3.frac (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6aa8f44326bf33
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G015082P00AtanSeries.lo) = q11EdgeS004G015082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G015082P00AtanSeries.hi) = q11EdgeS004G015082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G015082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f7804f1d27ed65c : q11EdgeS004G015082P00AtanPositive.lo = N3.frac (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_875585043cf7734b : q11EdgeS004G015082P00AtanPositive.hi = N3.frac (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G015082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G015082P00AtanPositive_exact : atanP q11EdgeS004G015082P00AtanMagnitude = q11EdgeS004G015082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G015082P00AtanMagnitude q11EdgeS004G015082P00AtanReduced q11EdgeS004G015082P00AtanShifted q11EdgeS004G015082P00AtanPositive
    q11EdgeS004G015082P00AtanReduced_exact q11EdgeS004G015082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00AtanMagnitude = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (1 : Int) * 1320733526562500000 < (3427977974669394933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107244448106894932 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G015082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G015082P00AtanShifted.lo = N3.frac (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c1af74b6f444938
  have hBridge24 : q11EdgeS004G015082P00AtanShifted.hi = N3.frac (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b6aa8f44326bf33
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (98591216334506016695498874660991272915411101188421462593427135517026414413074814466203869816697741764712360738797923886474144213347608139103833353850250060586471660698162071 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P00AtanShifted.hi) = N3.frac (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (492956081671298503225866530000170922225530248218198280996822845128555476975369896662050311249272087526881519259960629715621591490023707403176015505515355379917121894978117133 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P00AtanShifted.lo) = N3.frac (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G015082P00AtanPositive.lo = N3.frac (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f7804f1d27ed65c
  have hBridge46 : q11EdgeS004G015082P00AtanPositive.hi = N3.frac (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_875585043cf7734b
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G015082P00AtanShifted.hi) = q11EdgeS004G015082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G015082P00AtanShifted.lo) = q11EdgeS004G015082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G015082P00AtanValue_exact : atanI q11EdgeS004G015082P00AtanArgument = q11EdgeS004G015082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G015082P00AtanArgument q11EdgeS004G015082P00AtanMagnitude q11EdgeS004G015082P00AtanPositive q11EdgeS004G015082P00AtanValue
    q11EdgeS004G015082P00AtanMagnitude_exact q11EdgeS004G015082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00AtanArgument = N3.frac (3427977974669394933) (1320733526562500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1320733526562500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1320733526562499999 rfl
  have hInt7 : (0 : Int) * 1320733526562500000 ≤ (3427977974669394933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3427977974669394933 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G015082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G015082P00AtanPositive.lo = N3.frac (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f7804f1d27ed65c
  have hBridge10 : q11EdgeS004G015082P00AtanPositive.hi = N3.frac (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_875585043cf7734b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1322759878297 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141168884645047332644943716004035633448859595923512992356744841936134652687851213976658155845080255898127014570497981371871353402233899485925933501191762704916470226030166016 rfl
  have hInt13 : (322524656001139382031282373118379608119669495428522656640896179513384806572101579217588965596027482807772672461163041466439114249556611777388962500306385287476890516249947241 : Int) * 1099511627776 < ((1322759878297 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126921806141646686509136520166144737117683387647414013901936721110938705237691632068281664716411294572530604859549188443783539908874114205141672908378131695083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS004G015082P00AtanPositive.lo) = N3.frac (1322759878297) 1099511627776 := root129_rdn_cert (1322759878297 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1322759878299 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 719527783865093028724978084566683706394357882018580732540552743298484518174932317642535719708419534081409569149425141323111990682252091928836604113282078964090917203803635711 rfl
  have hInt17 : (1612623280006928490414741976166350833428724740770776824438957304612773803106979110833090699762492606486667142253881485810711141310248571424679336098045521702676379150001676787 : Int) * 1099511627776 ≤ (1322759878299 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 620925670068377067045423096284218146438357035836054298752855071936882271452781912582163383099038218271878528000810707755162475873287976526501427934567393035909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS004G015082P00AtanPositive.hi) = N3.frac (1322759878299) 1099511627776 := root129_rup_cert (1322759878299 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G015082P00AtanValue.lo = N3.frac (1322759878297) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G015082P00AtanValue.hi = N3.frac (1322759878299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1322759878297 : Int) * 1099511627776 = (1322759878297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G015082P00AtanPositive.lo) = q11EdgeS004G015082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1322759878299 : Int) * 1099511627776 = (1322759878299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G015082P00AtanPositive.hi) = q11EdgeS004G015082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G015082P00 : EV := ⟨⟨((10241366025 : Rat) / 34359738368), ((81930928201 : Rat) / 274877906944)⟩, ⟨((1530038242381 : Rat) / 2199023255552), ((1530038242383 : Rat) / 2199023255552)⟩, ⟨((1322759878297 : Rat) / 1099511627776), ((1322759878299 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G015082P00AtU_exact : edge q11EdgeS004G015082P00U q11EdgeS004G015082Y = q11EdgeS004G015082P00 := by
  refine q11Edge082_exact q11EdgeS004G015082P00U q11EdgeS004G015082Y q11EdgeS004G015082P00LogArgument q11EdgeS004G015082P00AtanArgument q11EdgeS004G015082P00LogValue q11EdgeS004G015082P00AtanValue q11EdgeS004G015082P00
    q11EdgeS004G015082P00LogArgument_exact q11EdgeS004G015082P00AtanArgument_exact q11EdgeS004G015082P00LogValue_exact q11EdgeS004G015082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G015082P00U = N3.frac (10283933924008184799) (5495913327066005000) := rfl
  have hBridge5 : q11EdgeS004G015082Y = N3.frac (792440115937500) (1099182665413201) := rfl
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
  have hInt17 : 0 < (5495913327066005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5495913327066004999 rfl
  have hInt18 : (0 : Int) * 5495913327066005000 ≤ (10283933924008184799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10283933924008184799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G015082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1099182665413201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099182665413200 rfl
  have hInt22 : (0 : Int) * 1099182665413201 ≤ (792440115937500 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 792440115937500 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G015082P00LogValue.lo = N3.frac (1530038242381) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G015082P00LogValue.hi = N3.frac (1530038242383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1530038242381 : Int) * (2199023255552 : Int) = (1530038242381 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) = N3.frac (1530038242381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1530038242383 : Int) * (2199023255552 : Int) = (1530038242383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) = N3.frac (1530038242383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G015082P00AtanValue.lo = N3.frac (1322759878297) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G015082P00AtanValue.hi = N3.frac (1322759878299) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1530038242381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-668985013171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) - (1 : Rat)) = N3.frac (-668985013171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10283933924008184799 : Int) * (-668985013171 : Int) * (12085641216716310071486709760000 : Int) = (-6879797671602309220870816987629 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) - (1 : Rat))) = N3.frac (-6879797671602309220870816987629) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (792440115937500 : Int) * (1322759878297 : Int) * (302141030417907751787167744 : Int) = (262051997828787017514609375 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.lo) = N3.frac (262051997828787017514609375) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6879797671602309220870816987629 : Int) * 302141030417907751787167744 + (262051997828787017514609375 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (3602282241549171479713558012371 : Int) * 12085641216716310071486709760000 * 302141030417907751787167744 := rfl
  have hBridge57 : ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.lo)) = N3.frac (3602282241549171479713558012371) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1530038242383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-668985013169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) - (1 : Rat)) = N3.frac (-668985013169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5495913327066005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10283933924008184799 : Int) * (-668985013169 : Int) * (12085641216716310071486709760000 : Int) = (-6879797671581741353022800618031 : Int) * 5495913327066005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) - (1 : Rat))) = N3.frac (-6879797671581741353022800618031) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1099182665413201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (792440115937500 : Int) * (1322759878299 : Int) * (302141030417907751787167744 : Int) = (262051997829183237572578125 : Int) * 1099182665413201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.hi) = N3.frac (262051997829183237572578125) (302141030417907751787167744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (302141030417907751787167744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12085641216716310071486709760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6879797671581741353022800618031 : Int) * 302141030417907751787167744 + (262051997829183237572578125 : Int) * 12085641216716310071486709760000) * (12085641216716310071486709760000 : Int) = (3602282241585588149880324381969 : Int) * 12085641216716310071486709760000 * 302141030417907751787167744 := rfl
  have hBridge77 : ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.hi)) = N3.frac (3602282241585588149880324381969) (12085641216716310071486709760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (327723712800 : Int) * 12085641216716310071486709760000 ≤ (3602282241549171479713558012371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3328992660350793995448427216896 rfl
  have hInt80 : (3602282241549171479713558012371 : Int) * 1099511627776 < ((327723712800 : Int)+1) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8756648556365516076038282543103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.lo))) = N3.frac (327723712800) 1099511627776 := root129_rdn_cert (327723712800 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12085641216716310071486709760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((327723712804 : Int)-1) * 12085641216716310071486709760000 < (3602282241585588149880324381969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7112621303444852195979316690943 rfl
  have hInt84 : (3602282241585588149880324381969 : Int) * 1099511627776 ≤ (327723712804 : Int) * 12085641216716310071486709760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4973019913271457875507393069056 rfl
  have hBridge85 : (rup ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.hi))) = N3.frac (327723712804) 1099511627776 := root129_rup_cert (327723712804 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G015082P00.g.lo = N3.frac (10241366025) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (327723712800 : Int) * 34359738368 = (10241366025 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.lo))) = q11EdgeS004G015082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G015082P00.g.hi = N3.frac (81930928201) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (327723712804 : Int) * 274877906944 = (81930928201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G015082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G015082Y * q11EdgeS004G015082P00AtanValue.hi))) = q11EdgeS004G015082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G015082P00.l.lo = N3.frac (1530038242381) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1530038242381 : Int) * 2199023255552 = (1530038242381 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.lo) = q11EdgeS004G015082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G015082P00.l.hi = N3.frac (1530038242383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1530038242383 : Int) * 2199023255552 = (1530038242383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G015082P00LogValue.hi) = q11EdgeS004G015082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G015082P00.a.lo = N3.frac (1322759878297) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1322759878297 : Int) * 1099511627776 = (1322759878297 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G015082P00AtanValue.lo = q11EdgeS004G015082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G015082P00.a.hi = N3.frac (1322759878299) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1322759878299 : Int) * 1099511627776 = (1322759878299 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G015082P00AtanValue.hi = q11EdgeS004G015082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G015082P00_exact : edge (q11EdgeS004G015082X - pinnedEdge 0) q11EdgeS004G015082Y = q11EdgeS004G015082P00 := by
  rw [q11EdgeS004G015082P00U_exact]
  exact q11EdgeS004G015082P00AtU_exact

end Li2Lean.P0.Q11Data
end
