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
def q11EdgeS004G000082F00U : Rat := ((585784656504694795581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082F00LogArgument : Rat := ((356650164182984206936429646958547377127561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082F00AtanArgument : Rat := ((585784656504694795581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082F00U_exact : q11EdgeS004G000082X + frequencyEdge 0 = q11EdgeS004G000082F00U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 2 + (1 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (585784656504694795581 : Int) * 212877805902500845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G000082X + frequencyEdge 0) = N3.frac (585784656504694795581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082F00U = N3.frac (585784656504694795581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (585784656504694795581 : Int) * 212877805902500845000 = (585784656504694795581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X + frequencyEdge 0) = q11EdgeS004G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082F00LogArgument_exact : q11EdgeS004G000082F00U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082F00LogArgument := by
  have hBridge1 : q11EdgeS004G000082F00U = N3.frac (585784656504694795581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (585784656504694795581 : Int) * (585784656504694795581 : Int) * (45316960245862823602998225225714025000000 : Int) = (343143663796323270683529646958547377127561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082F00U * q11EdgeS004G000082F00U) = N3.frac (343143663796323270683529646958547377127561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00U ^ 2) = (q11EdgeS004G000082F00U * q11EdgeS004G000082F00U) := pow_two q11EdgeS004G000082F00U
  have hBridge8 : (q11EdgeS004G000082F00U ^ 2) = N3.frac (343143663796323270683529646958547377127561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((343143663796323270683529646958547377127561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082F00U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082F00LogArgument = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 = (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082F00U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082F00AtanArgument_exact : q11EdgeS004G000082F00U / q11EdgeS004G000082Y = q11EdgeS004G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G000082F00U = N3.frac (585784656504694795581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (585784656504694795581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (585784656504694795581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082F00U / q11EdgeS004G000082Y) = N3.frac (585784656504694795581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082F00AtanArgument = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (585784656504694795581 : Int) * 116217470230000000000 = (585784656504694795581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082F00U / q11EdgeS004G000082Y) = q11EdgeS004G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082F00LogK : Int := 3
def q11EdgeS004G000082F00LogDown : Rat := ((540830905857 : Rat) / 549755813888)
def q11EdgeS004G000082F00LogUp : Rat := ((1081661811715 : Rat) / 1099511627776)
def q11EdgeS004G000082F00LogY : Rat := ((-8924908031 : Rat) / 1090586719745)
theorem q11EdgeS004G000082F00LogK_exact : logRed q11EdgeS004G000082F00LogArgument = q11EdgeS004G000082F00LogK := by
  have hBridge1 : q11EdgeS004G000082F00LogArgument = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12864884704997516949268184568676298570041 : Int) * 356650164182984206936429646958547377127561 + (-101248257105934387206787352600135700679134 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082F00LogArgument.num = (356650164182984206936429646958547377127561 : Int) ∧ q11EdgeS004G000082F00LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (12864884704997516949268184568676298570041) (-101248257105934387206787352600135700679134) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 356650164182984206936429646958547377127561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (356650164182984206936429646958547377127561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 356650164182984206936429646958547377127561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356650164182984206936429646958547377127561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082F00LogArgument / pow2z (3 : Int)) = N3.frac (356650164182984206936429646958547377127561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (362535681966902588823985801805712200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362535681966902588823985801805712199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (356650164182984206936429646958547377127561 : Int) * 3 ≤ (4 : Int) * 362535681966902588823985801805712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380192235318657734486654266347206668617317 rfl
  have hBridge42 : (q11EdgeS004G000082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (362535681966902588823985801805712200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362535681966902588823985801805712199999999 rfl
  have hInt45 : (2 : Int) * 362535681966902588823985801805712200000000 ≤ (356650164182984206936429646958547377127561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344879128615147443161317337264217731382683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 356650164182984206936429646958547377127561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G000082F00LogDown_exact : rdn (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK) = q11EdgeS004G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogArgument = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356650164182984206936429646958547377127561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK) = N3.frac (356650164182984206936429646958547377127561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (362535681966902588823985801805712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081661811714 : Int) * 362535681966902588823985801805712200000000 ≤ (356650164182984206936429646958547377127561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120245277664900241317843335867235502734336 rfl
  have hInt18 : (356650164182984206936429646958547377127561 : Int) * 1099511627776 < ((1081661811714 : Int)+1) * 362535681966902588823985801805712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242290404302002347506142465938476697265663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK)) = N3.frac (1081661811714) 1099511627776 := root129_rdn_cert (1081661811714 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F00LogDown = N3.frac (540830905857) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081661811714 : Int) * 549755813888 = (540830905857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK)) = q11EdgeS004G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F00LogUp_exact : rup (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK) = q11EdgeS004G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogArgument = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356650164182984206936429646958547377127561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (356650164182984206936429646958547377127561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK) = N3.frac (356650164182984206936429646958547377127561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (362535681966902588823985801805712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081661811715 : Int)-1) * 362535681966902588823985801805712200000000 < (356650164182984206936429646958547377127561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120245277664900241317843335867235502734335 rfl
  have hInt18 : (356650164182984206936429646958547377127561 : Int) * 1099511627776 ≤ (1081661811715 : Int) * 362535681966902588823985801805712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242290404302002347506142465938476697265664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK)) = N3.frac (1081661811715) 1099511627776 := root129_rup_cert (1081661811715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F00LogUp = N3.frac (1081661811715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081661811715 : Int) * 1099511627776 = (1081661811715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082F00LogArgument / pow2z q11EdgeS004G000082F00LogK)) = q11EdgeS004G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F00LogY_exact : logCoordinate q11EdgeS004G000082F00LogDown = q11EdgeS004G000082F00LogY := by
  have hBridge1 : q11EdgeS004G000082F00LogDown = N3.frac (540830905857) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540830905857 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-8924908031 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082F00LogDown - (1 : Rat)) = N3.frac (-8924908031) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540830905857 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1090586719745 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082F00LogDown + (1 : Rat)) = N3.frac (1090586719745) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-8924908031 : Int) * 549755813888 * (1090586719745 : Int) = (-8924908031 : Int) * 549755813888 * (1090586719745 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082F00LogDown - (1 : Rat)) / (q11EdgeS004G000082F00LogDown + (1 : Rat))) = N3.frac (-8924908031) (1090586719745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082F00LogDown = ((q11EdgeS004G000082F00LogDown - (1 : Rat)) / (q11EdgeS004G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082F00LogDown = N3.frac (-8924908031) (1090586719745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt23 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-8924908031 : Int) * 1090586719745 = (-8924908031 : Int) * 1090586719745 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082F00LogDown = q11EdgeS004G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082F00LogH0 : Rat := ((1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388 : Rat) / 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125)
def q11EdgeS004G000082F00LogH1 : Rat := ((462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583 : Rat) / 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125)
def q11EdgeS004G000082F00LogH2 : Rat := ((233208961721705902246296057454335317913999384620495067533810043809301391328 : Rat) / 1165989028912915894068354393151330856403896427543362206180766580360845203125)
def q11EdgeS004G000082F00LogH3 : Rat := ((140055006063543230480586505003338304782601695504623 : Rat) / 980333975430113242662050790343408716064939697683125)
def q11EdgeS004G000082F00LogH4 : Rat := ((13083890211976007176187924 : Rat) / 117748559935131758113637475)
def q11EdgeS004G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F00LogP1 : Rat := ((79653983361808296961 : Rat) / 1189379393284159172865025)
def q11EdgeS004G000082F00LogP2 : Rat := ((6344757065403233001686135075819161835521 : Rat) / 1414623341168994578155917446382985160266868250625)
def q11EdgeS004G000082F00LogP3 : Rat := ((505385173722344758126162199748535801149176085863299806151681 : Rat) / 1682523851245188880329515718833089258880081425026496690015536190996890625)
def q11EdgeS004G000082F00LogP4 : Rat := ((40255942218984245097741121723344686049499093074482969417617704110924133857341441 : Rat) / 2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625)
def q11EdgeS004G000082F00LogP5 : Rat := ((3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801 : Rat) / 2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625)
def q11EdgeS004G000082F00LogP6 : Rat := ((255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761 : Rat) / 2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625)
theorem q11EdgeS004G000082F00LogH6_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 6 0 = q11EdgeS004G000082F00LogH6 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082F00LogH5_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 5 1 = q11EdgeS004G000082F00LogH5 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1189379393284159172865025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH6)) = q11EdgeS004G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 5 0 q11EdgeS004G000082F00LogH6 q11EdgeS004G000082F00LogH5 q11EdgeS004G000082F00LogH6_exact hBridge32
theorem q11EdgeS004G000082F00LogH4_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 4 2 = q11EdgeS004G000082F00LogH4 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH4 = N3.frac (13083890211976007176187924) (117748559935131758113637475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13083173326125750901515275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (1 : Int) * (13083173326125750901515275 : Int) = (79653983361808296961 : Int) * 1189379393284159172865025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH5) = N3.frac (79653983361808296961) (13083173326125750901515275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13083173326125750901515275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117748559935131758113637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13083173326125750901515275 + (79653983361808296961 : Int) * 9) * (117748559935131758113637475 : Int) = (13083890211976007176187924 : Int) * 9 * 13083173326125750901515275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH5)) = N3.frac (13083890211976007176187924) (117748559935131758113637475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117748559935131758113637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117748559935131758113637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13083890211976007176187924 : Int) * 117748559935131758113637475 = (13083890211976007176187924 : Int) * 117748559935131758113637475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH5)) = q11EdgeS004G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 4 1 q11EdgeS004G000082F00LogH5 q11EdgeS004G000082F00LogH4 q11EdgeS004G000082F00LogH5_exact hBridge32
theorem q11EdgeS004G000082F00LogH3_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 3 3 = q11EdgeS004G000082F00LogH3 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH3 = N3.frac (140055006063543230480586505003338304782601695504623) (980333975430113242662050790343408716064939697683125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH4 = N3.frac (13083890211976007176187924) (117748559935131758113637475) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117748559935131758113637475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140047710775730463237435827191915530866419956811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (13083890211976007176187924 : Int) * (140047710775730463237435827191915530866419956811875 : Int) = (1042183973252463307239687346110559454534098964 : Int) * 1189379393284159172865025 * 117748559935131758113637475 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH4) = N3.frac (1042183973252463307239687346110559454534098964) (140047710775730463237435827191915530866419956811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140047710775730463237435827191915530866419956811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (980333975430113242662050790343408716064939697683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140047710775730463237435827191915530866419956811875 + (1042183973252463307239687346110559454534098964 : Int) * 7) * (980333975430113242662050790343408716064939697683125 : Int) = (140055006063543230480586505003338304782601695504623 : Int) * 7 * 140047710775730463237435827191915530866419956811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH4)) = N3.frac (140055006063543230480586505003338304782601695504623) (980333975430113242662050790343408716064939697683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (980333975430113242662050790343408716064939697683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (980333975430113242662050790343408716064939697683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140055006063543230480586505003338304782601695504623 : Int) * 980333975430113242662050790343408716064939697683125 = (140055006063543230480586505003338304782601695504623 : Int) * 980333975430113242662050790343408716064939697683125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH4)) = q11EdgeS004G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 3 2 q11EdgeS004G000082F00LogH4 q11EdgeS004G000082F00LogH3 q11EdgeS004G000082F00LogH4_exact hBridge32
theorem q11EdgeS004G000082F00LogH2_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 2 4 = q11EdgeS004G000082F00LogH2 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH2 = N3.frac (233208961721705902246296057454335317913999384620495067533810043809301391328) (1165989028912915894068354393151330856403896427543362206180766580360845203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH3 = N3.frac (140055006063543230480586505003338304782601695504623) (980333975430113242662050790343408716064939697683125) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (980333975430113242662050790343408716064939697683125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (140055006063543230480586505003338304782601695504623 : Int) * (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) = (11155939122723432625178824069146633220099111822626297656727737132350703 : Int) * 1189379393284159172865025 * 980333975430113242662050790343408716064939697683125 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH3) = N3.frac (11155939122723432625178824069146633220099111822626297656727737132350703) (1165989028912915894068354393151330856403896427543362206180766580360845203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1165989028912915894068354393151330856403896427543362206180766580360845203125 + (11155939122723432625178824069146633220099111822626297656727737132350703 : Int) * 5) * (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) = (233208961721705902246296057454335317913999384620495067533810043809301391328 : Int) * 5 * 1165989028912915894068354393151330856403896427543362206180766580360845203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH3)) = N3.frac (233208961721705902246296057454335317913999384620495067533810043809301391328) (1165989028912915894068354393151330856403896427543362206180766580360845203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233208961721705902246296057454335317913999384620495067533810043809301391328 : Int) * 1165989028912915894068354393151330856403896427543362206180766580360845203125 = (233208961721705902246296057454335317913999384620495067533810043809301391328 : Int) * 1165989028912915894068354393151330856403896427543362206180766580360845203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH3)) = q11EdgeS004G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 2 3 q11EdgeS004G000082F00LogH3 q11EdgeS004G000082F00LogH2 q11EdgeS004G000082F00LogH3_exact hBridge32
theorem q11EdgeS004G000082F00LogH1_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 1 5 = q11EdgeS004G000082F00LogH1 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH1 = N3.frac (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583) (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH2 = N3.frac (233208961721705902246296057454335317913999384620495067533810043809301391328) (1165989028912915894068354393151330856403896427543362206180766580360845203125) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1165989028912915894068354393151330856403896427543362206180766580360845203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (233208961721705902246296057454335317913999384620495067533810043809301391328 : Int) * (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) = (18576022756805349945099578892868969607182972845270007970865292835923842505036996871551494154208 : Int) * 1189379393284159172865025 * 1165989028912915894068354393151330856403896427543362206180766580360845203125 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH2) = N3.frac (18576022756805349945099578892868969607182972845270007970865292835923842505036996871551494154208) (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 + (18576022756805349945099578892868969607182972845270007970865292835923842505036996871551494154208 : Int) * 3) * (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) = (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583 : Int) * 3 * 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH2)) = N3.frac (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583) (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583 : Int) * 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 = (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583 : Int) * 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH2)) = q11EdgeS004G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 1 4 q11EdgeS004G000082F00LogH2 q11EdgeS004G000082F00LogH1 q11EdgeS004G000082F00LogH2_exact hBridge32
theorem q11EdgeS004G000082F00LogH0_exact : hsum (q11EdgeS004G000082F00LogY ^ 2) 0 6 = q11EdgeS004G000082F00LogH0 := by
  have hBridge1 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt2 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge6 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge8 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F00LogH0 = N3.frac (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388) (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F00LogH1 = N3.frac (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583) (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125) := rfl
  have hInt19 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79653983361808296961 : Int) * (462286350617566750007498282557130075022526983511480170825197968447630788796472053144142196271888583 : Int) * (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) = (36822949280482738631720074501287423116760693593319373446704583148948354230785083990879231444536850054526300534369496263 : Int) * 1189379393284159172865025 * 1386803323784429833972659548934711618158759401615904702451681309464384594861901048441811934333203125 := rfl
  have hBridge23 : ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH1) = N3.frac (36822949280482738631720074501287423116760693593319373446704583148948354230785083990879231444536850054526300534369496263) (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 + (36822949280482738631720074501287423116760693593319373446704583148948354230785083990879231444536850054526300534369496263 : Int) * 1) * (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) = (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388 : Int) * 1 * 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH1)) = N3.frac (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388) (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388 : Int) * 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 = (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388 : Int) * 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F00LogY ^ 2) * q11EdgeS004G000082F00LogH1)) = q11EdgeS004G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 0 5 q11EdgeS004G000082F00LogH1 q11EdgeS004G000082F00LogH0 q11EdgeS004G000082F00LogH1_exact hBridge32
theorem q11EdgeS004G000082F00LogP0_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F00LogP0 := by
  have hBridge1 : q11EdgeS004G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082F00LogP1_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F00LogP1 := by
  have hBridge1 : q11EdgeS004G000082F00LogP1 = N3.frac (79653983361808296961) (1189379393284159172865025) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79653983361808296961 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP0 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79653983361808296961 : Int) * 1189379393284159172865025 = (79653983361808296961 : Int) * 1189379393284159172865025 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP0 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 0 q11EdgeS004G000082F00LogP0 q11EdgeS004G000082F00LogP1 q11EdgeS004G000082F00LogP0_exact hBridge19
theorem q11EdgeS004G000082F00LogP2_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F00LogP2 := by
  have hBridge1 : q11EdgeS004G000082F00LogP2 = N3.frac (6344757065403233001686135075819161835521) (1414623341168994578155917446382985160266868250625) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP1 = N3.frac (79653983361808296961) (1189379393284159172865025) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1414623341168994578155917446382985160266868250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79653983361808296961 : Int) * (79653983361808296961 : Int) * (1414623341168994578155917446382985160266868250625 : Int) = (6344757065403233001686135075819161835521 : Int) * 1189379393284159172865025 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP1 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (6344757065403233001686135075819161835521) (1414623341168994578155917446382985160266868250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1414623341168994578155917446382985160266868250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1414623341168994578155917446382985160266868250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6344757065403233001686135075819161835521 : Int) * 1414623341168994578155917446382985160266868250625 = (6344757065403233001686135075819161835521 : Int) * 1414623341168994578155917446382985160266868250625 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP1 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 1 q11EdgeS004G000082F00LogP1 q11EdgeS004G000082F00LogP2 q11EdgeS004G000082F00LogP1_exact hBridge19
theorem q11EdgeS004G000082F00LogP3_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F00LogP3 := by
  have hBridge1 : q11EdgeS004G000082F00LogP3 = N3.frac (505385173722344758126162199748535801149176085863299806151681) (1682523851245188880329515718833089258880081425026496690015536190996890625) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP2 = N3.frac (6344757065403233001686135075819161835521) (1414623341168994578155917446382985160266868250625) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (1414623341168994578155917446382985160266868250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1682523851245188880329515718833089258880081425026496690015536190996890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6344757065403233001686135075819161835521 : Int) * (79653983361808296961 : Int) * (1682523851245188880329515718833089258880081425026496690015536190996890625 : Int) = (505385173722344758126162199748535801149176085863299806151681 : Int) * 1414623341168994578155917446382985160266868250625 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP2 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (505385173722344758126162199748535801149176085863299806151681) (1682523851245188880329515718833089258880081425026496690015536190996890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1682523851245188880329515718833089258880081425026496690015536190996890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1682523851245188880329515718833089258880081425026496690015536190996890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (505385173722344758126162199748535801149176085863299806151681 : Int) * 1682523851245188880329515718833089258880081425026496690015536190996890625 = (505385173722344758126162199748535801149176085863299806151681 : Int) * 1682523851245188880329515718833089258880081425026496690015536190996890625 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP2 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 2 q11EdgeS004G000082F00LogP2 q11EdgeS004G000082F00LogP3 q11EdgeS004G000082F00LogP2_exact hBridge19
theorem q11EdgeS004G000082F00LogP4_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F00LogP4 := by
  have hBridge1 : q11EdgeS004G000082F00LogP4 = N3.frac (40255942218984245097741121723344686049499093074482969417617704110924133857341441) (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP3 = N3.frac (505385173722344758126162199748535801149176085863299806151681) (1682523851245188880329515718833089258880081425026496690015536190996890625) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (1682523851245188880329515718833089258880081425026496690015536190996890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (505385173722344758126162199748535801149176085863299806151681 : Int) * (79653983361808296961 : Int) * (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 : Int) = (40255942218984245097741121723344686049499093074482969417617704110924133857341441 : Int) * 1682523851245188880329515718833089258880081425026496690015536190996890625 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP3 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (40255942218984245097741121723344686049499093074482969417617704110924133857341441) (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40255942218984245097741121723344686049499093074482969417617704110924133857341441 : Int) * 2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 = (40255942218984245097741121723344686049499093074482969417617704110924133857341441 : Int) * 2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP3 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 3 q11EdgeS004G000082F00LogP3 q11EdgeS004G000082F00LogP4 q11EdgeS004G000082F00LogP3_exact hBridge19
theorem q11EdgeS004G000082F00LogP5_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F00LogP5 := by
  have hBridge1 : q11EdgeS004G000082F00LogP5 = N3.frac (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801) (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP4 = N3.frac (40255942218984245097741121723344686049499093074482969417617704110924133857341441) (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40255942218984245097741121723344686049499093074482969417617704110924133857341441 : Int) * (79653983361808296961 : Int) * (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 : Int) = (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801 : Int) * 2001159197380129630552178281291070156073245889777640263278039407596514566900290113191647812890625 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP4 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801) (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801 : Int) * 2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 = (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801 : Int) * 2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP4 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 4 q11EdgeS004G000082F00LogP4 q11EdgeS004G000082F00LogP5 q11EdgeS004G000082F00LogP4_exact hBridge19
theorem q11EdgeS004G000082F00LogP6_exact : (q11EdgeS004G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F00LogP6 := by
  have hBridge1 : q11EdgeS004G000082F00LogP6 = N3.frac (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761) (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625) := rfl
  have hBridge2 : q11EdgeS004G000082F00LogP5 = N3.frac (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801) (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625) := rfl
  have hBridge3 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hInt4 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge8 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge10 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge9.trans hBridge8
  have hInt11 : (2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3206546151724887233094413690256156564508280174628765992173153194337088586698669073408209495299660801 : Int) * (79653983361808296961 : Int) * (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 : Int) = (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761 : Int) * 2380137512044993512546238998813875795427264064240966966458871747969075037083607074324283426722877512880841075908212890625 * 1189379393284159172865025 := rfl
  have hBridge15 : (q11EdgeS004G000082F00LogP5 * (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761) (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761 : Int) * 2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 = (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761 : Int) * 2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 := rfl
  have hBridge19 : (q11EdgeS004G000082F00LogP5 * (q11EdgeS004G000082F00LogY ^ 2)) = q11EdgeS004G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00LogY ^ 2) 5 q11EdgeS004G000082F00LogP5 q11EdgeS004G000082F00LogP6 q11EdgeS004G000082F00LogP5_exact hBridge19
def q11EdgeS004G000082F00LogPositive : QI := ⟨((2268373861075 : Rat) / 1099511627776), ((2268373861077 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082F00LogPositive_exact : logPos q11EdgeS004G000082F00LogArgument q11EdgeS004G000082F00LogK = q11EdgeS004G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082F00LogArgument q11EdgeS004G000082F00LogK q11EdgeS004G000082F00LogDown q11EdgeS004G000082F00LogUp q11EdgeS004G000082F00LogY q11EdgeS004G000082F00LogH0 q11EdgeS004G000082F00LogP6 q11EdgeS004G000082F00LogPositive
    q11EdgeS004G000082F00LogDown_exact q11EdgeS004G000082F00LogUp_exact q11EdgeS004G000082F00LogY_exact q11EdgeS004G000082F00LogH0_exact q11EdgeS004G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00LogDown = N3.frac (540830905857) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082F00LogUp = N3.frac (1081661811715) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F00LogY = N3.frac (-8924908031) (1090586719745) := rfl
  have hBridge7 : q11EdgeS004G000082F00LogH0 = N3.frac (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388) (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125) := rfl
  have hBridge8 : q11EdgeS004G000082F00LogP6 = N3.frac (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761) (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540830905857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540830905856 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1090586719745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1090586719744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-8924908031 : Int) * 1 < (0 : Int) * 1090586719745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8924908030 rfl
  have hBridge16 : q11EdgeS004G000082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082F00LogY) = N3.frac (8924908031) (1090586719745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-8924908031) (1090586719745))
  have hInt18 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-8924908031 : Int) * (1649472118796460986933175346252517213654210757212583427129444825925717949053170487590719293950398653276477391904925902699388 : Int) * (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) = (-14721386959957120716658082708100296634108208444013177003045085403475837132945490130710596467644562656278817538402207577461692539985028 : Int) * 1090586719745 * 1649435295847180504194543626178015926231093996518990107755998121342569000698939702506728414718954116426422865604391533203125 := rfl
  have hBridge22 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0) = N3.frac (-14721386959957120716658082708100296634108208444013177003045085403475837132945490130710596467644562656278817538402207577461692539985028) (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14721386959957120716658082708100296634108208444013177003045085403475837132945490130710596467644562656278817538402207577461692539985028 : Int) * (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) = (-29442773919914241433316165416200593268216416888026354006090170806951674265890980261421192935289125312557635076804415154923385079970056 : Int) * 1 * 1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) = N3.frac (-29442773919914241433316165416200593268216416888026354006090170806951674265890980261421192935289125312557635076804415154923385079970056) (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3087327232921023689191324123967201804603116895739168845310199232939275898142697883964049733314985349600994956395936820046884127001907603354966401793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8924908031 : Int) * (255414173818364590624249227884292416029064318839238144017011981627284163222848903408319125934181930799299991770779125761 : Int) * (3087327232921023689191324123967201804603116895739168845310199232939275898142697883964049733314985349600994956395936820046884127001907603354966401793212890625 : Int) = (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 1090586719745 * 2830886510008942479368907459469406712350041826466059948959441317902654668496123650240818322202194082981823258911773426939754365312228418212890625 := rfl
  have hBridge32 : ((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) = N3.frac (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591) (3087327232921023689191324123967201804603116895739168845310199232939275898142697883964049733314985349600994956395936820046884127001907603354966401793212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1090586719745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-8924908031 : Int) * (-8924908031 : Int) * (1189379393284159172865025 : Int) = (79653983361808296961 : Int) * 1090586719745 * 1090586719745 := rfl
  have hBridge37 : (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) = N3.frac (79653983361808296961) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082F00LogY ^ 2) = (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogY) := pow_two q11EdgeS004G000082F00LogY
  have hBridge39 : (q11EdgeS004G000082F00LogY ^ 2) = N3.frac (79653983361808296961) (1189379393284159172865025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1189379393284159172865025 - (79653983361808296961 : Int) * 1) * (1189379393284159172865025 : Int) = (1189299739300797364568064 : Int) * 1 * 1189379393284159172865025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2)) = N3.frac (1189299739300797364568064) (1189379393284159172865025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3087327232921023689191324123967201804603116895739168845310199232939275898142697883964049733314985349600994956395936820046884127001907603354966401793212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1189379393284159172865025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3087120471383509144677851557552876012122437754167057800138596083606607272966570544750984558539339716438946960422028530976188774724906249306190643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1189299739300797364568064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 1189379393284159172865025 * (3087120471383509144677851557552876012122437754167057800138596083606607272966570544750984558539339716438946960422028530976188774724906249306190643200000000000 : Int) = (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 3087327232921023689191324123967201804603116895739168845310199232939275898142697883964049733314985349600994956395936820046884127001907603354966401793212890625 * (1189299739300797364568064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))) = N3.frac (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591) (3087120471383509144677851557552876012122437754167057800138596083606607272966570544750984558539339716438946960422028530976188774724906249306190643200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3087120471383509144677851557552876012122437754167057800138596083606607272966570544750984558539339716438946960422028530976188774724906249306190643200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * (1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 : Int) = (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 1 * 3087120471383509144677851557552876012122437754167057800138596083606607272966570544750984558539339716438946960422028530976188774724906249306190643200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2)))) = N3.frac (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591) (1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G000082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1081661811715 : Int) * 549755813888 - (540830905857 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081661811714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540830905857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1081661811714 : Int) = (1 : Int) * 1099511627776 * (540830905857 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) / q11EdgeS004G000082F00LogDown) = N3.frac (1) (1081661811714) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29442773919914241433316165416200593268216416888026354006090170806951674265890980261421192935289125312557635076804415154923385079970056 : Int) * 1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 - (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125) * (2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000 : Int) = (-35369983179036689939100439845116144818935077138804681741779686792018119181681899415489370023152149270838395519604460933442536404665588342922019516232752229 : Int) * 1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 * 1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) = N3.frac (-35369983179036689939100439845116144818935077138804681741779686792018119181681899415489370023152149270838395519604460933442536404665588342922019516232752229) (2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-35369983179036689939100439845116144818935077138804681741779686792018119181681899415489370023152149270838395519604460933442536404665588342922019516232752229 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000) * (105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000 : Int) = (217688994310377810469649556115715611460667895674002999418750074648241133794890771907318053784092997030356838853349692086481802986091761969914733098383648733371578063 : Int) * 2160984329968456401274496090287013208485706427916940460097017258524625091076599381325689190977537801507262872295419971683332142307434374514333450240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogK : Rat) * L2.lo)) = N3.frac (217688994310377810469649556115715611460667895674002999418750074648241133794890771907318053784092997030356838853349692086481802986091761969914733098383648733371578063) (105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29442773919914241433316165416200593268216416888026354006090170806951674265890980261421192935289125312557635076804415154923385079970056 : Int) * 1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 + (2279548011142752070148389237290070522570189268623861109458964835448572877066719020728450639260880691605758745733260530631507886591 : Int) * 1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125) * (10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000 : Int) = (-176849915895183449695502167311908568096146403616574086647911117977440835174353964651939153835740467420125687399713355014882999542705501448962668740053348871 : Int) * 1798852228729600206876442546600779900420736702486407870217718074003374801903579262456359095599928145910657334643756349062647346533203125 * 1543560235691754572338925778776438006061218877083528900069298041803303636483285272375492279269669858219473480211014265488094387362453124653095321600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) = N3.frac (-176849915895183449695502167311908568096146403616574086647911117977440835174353964651939153835740467420125687399713355014882999542705501448962668740053348871) (10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081661811714 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-176849915895183449695502167311908568096146403616574086647911117977440835174353964651939153835740467420125687399713355014882999542705501448962668740053348871 : Int) * 1081661811714 + (1 : Int) * 10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000) * (327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000 : Int) = (-5359088360157401912698264605408857176326265943088301462698265138603480993795282942106753364128035450844723891974958648464420540101420730197128725456162087 : Int) * 10804921649842282006372480451435066042428532139584702300485086292623125455382996906628445954887689007536314361477099858416660711537171872571667251200000000000 * 1081661811714 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) / q11EdgeS004G000082F00LogDown)) = N3.frac (-5359088360157401912698264605408857176326265943088301462698265138603480993795282942106753364128035450844723891974958648464420540101420730197128725456162087) (327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5359088360157401912698264605408857176326265943088301462698265138603480993795282942106753364128035450844723891974958648464420540101420730197128725456162087 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000) * (3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000 : Int) = (6596636191226526094549298289076081290502905589472159623297570112684902323215978770766797488446024935814613436792885951096778046005033375625184511437679793498154769 : Int) * 327421868177038848677953953073789880073591883017718251529851099776458347132818088079649877420839060834433768529609086618686688228399147653686886400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) / q11EdgeS004G000082F00LogDown)) + ((q11EdgeS004G000082F00LogK : Rat) * L2.hi)) = N3.frac (6596636191226526094549298289076081290502905589472159623297570112684902323215978770766797488446024935814613436792885951096778046005033375625184511437679793498154769) (3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2268373861075 : Int) * 105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000 ≤ (217688994310377810469649556115715611460667895674002999418750074648241133794890771907318053784092997030356838853349692086481802986091761969914733098383648733371578063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61444119346319228844454888315396128776160713029264331691186244910172981999401507900091390053495827112445924769894388723206327090967128003819973371584408702983077888 rfl
  have hInt115 : (217688994310377810469649556115715611460667895674002999418750074648241133794890771907318053784092997030356838853349692086481802986091761969914733098383648733371578063 : Int) * 1099511627776 < ((2268373861075 : Int)+1) * 105516812986741035218481254408545566820591134175631858403174670826397709525224579166293417528200087964221819936299803304850202261105194068082688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44072693640421806374026366093149438044430421146367526711988425916224727525823071266202027474704260851775895166405414581643875170138066064262714628415591297016922111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogK : Rat) * L2.lo))) = N3.frac (2268373861075) 1099511627776 := root129_rdn_cert (2268373861075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2268373861077 : Int)-1) * 3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000 < (6596636191226526094549298289076081290502905589472159623297570112684902323215978770766797488446024935814613436792885951096778046005033375625184511437679793498154769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1914708510802064250906237667322138862061310047146288680600818569783637111520809792606834497705896982650230421007077604619267776945009437469863729819691315567263743 rfl
  have hInt119 : (6596636191226526094549298289076081290502905589472159623297570112684902323215978770766797488446024935814613436792885951096778046005033375625184511437679793498154769 : Int) * 1099511627776 ≤ (2268373861077 : Int) * 3197479181416395006620644072986229297593670732594904800096202146254476046218926641402830834187881453461267270796963736510612189730460426305536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1282770670614330755714406405664090435532360685448616119495383576470838934698116848795996336481984470811036849789886131891344412785450988835672270180308684432736256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) / q11EdgeS004G000082F00LogDown)) + ((q11EdgeS004G000082F00LogK : Rat) * L2.hi))) = N3.frac (2268373861077) 1099511627776 := root129_rup_cert (2268373861077 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082F00LogPositive.lo = N3.frac (2268373861075) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082F00LogPositive.hi = N3.frac (2268373861077) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2268373861075 : Int) * 1099511627776 = (2268373861075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogK : Rat) * L2.lo))) = q11EdgeS004G000082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2268373861077 : Int) * 1099511627776 = (2268373861077 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082F00LogY * q11EdgeS004G000082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F00LogY) * q11EdgeS004G000082F00LogP6) / ((1 : Rat) - (q11EdgeS004G000082F00LogY ^ 2))))) + ((q11EdgeS004G000082F00LogUp - q11EdgeS004G000082F00LogDown) / q11EdgeS004G000082F00LogDown)) + ((q11EdgeS004G000082F00LogK : Rat) * L2.hi))) = q11EdgeS004G000082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082F00LogValue : QI := ⟨((2268373861075 : Rat) / 1099511627776), ((2268373861077 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082F00LogValue_exact : logI q11EdgeS004G000082F00LogArgument = q11EdgeS004G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082F00LogArgument q11EdgeS004G000082F00LogK q11EdgeS004G000082F00LogPositive q11EdgeS004G000082F00LogValue q11EdgeS004G000082F00LogK_exact q11EdgeS004G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00LogArgument = N3.frac (356650164182984206936429646958547377127561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (356650164182984206936429646958547377127561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356650164182984206936429646958547377127560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F00LogPositive.lo = N3.frac (2268373861075) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082F00LogPositive.hi = N3.frac (2268373861077) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082F00LogValue.lo = N3.frac (2268373861075) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082F00LogValue.hi = N3.frac (2268373861077) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2268373861075 : Int) * 1099511627776 = (2268373861075 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082F00LogPositive.lo = q11EdgeS004G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2268373861077 : Int) * 1099511627776 = (2268373861077 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082F00LogPositive.hi = q11EdgeS004G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082F00AtanMagnitude : Rat := ((585784656504694795581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082F00AtanReduced : Rat := ((116217470230000000000 : Rat) / 585784656504694795581)
def q11EdgeS004G000082F00AtanRatio : Rat := ((-120914775584694795581 : Rat) / 2459356096248779182324)
def q11EdgeS004G000082F00AtanDown : Rat := ((-1689303985 : Rat) / 34359738368)
def q11EdgeS004G000082F00AtanUp : Rat := ((-54057727519 : Rat) / 1099511627776)
def q11EdgeS004G000082F00AtanIndex : Nat := 1
theorem q11EdgeS004G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082F00AtanArgument = q11EdgeS004G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082F00AtanArgument = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (585784656504694795581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585784656504694795581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082F00AtanMagnitude = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585784656504694795581 : Int) * 116217470230000000000 = (585784656504694795581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082F00AtanArgument = q11EdgeS004G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082F00AtanMagnitude = q11EdgeS004G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G000082F00AtanMagnitude = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (585784656504694795581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469567186274694795580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (585784656504694795581 : Int) = (116217470230000000000 : Int) * 1 * (585784656504694795581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082F00AtanMagnitude) = N3.frac (116217470230000000000) (585784656504694795581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082F00AtanReduced = N3.frac (116217470230000000000) (585784656504694795581) := rfl
  have hInt14 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 585784656504694795581 = (116217470230000000000 : Int) * 585784656504694795581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082F00AtanMagnitude) = q11EdgeS004G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082F00AtanIndex_exact : atIdx q11EdgeS004G000082F00AtanReduced = q11EdgeS004G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G000082F00AtanReduced = N3.frac (116217470230000000000) (585784656504694795581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (585784656504694795581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585784656504694795580 rfl
  have hInt12 : (1 : Int) * 585784656504694795581 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343955105335305204419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (585784656504694795581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585784656504694795580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 585784656504694795581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827614207674084386742 rfl
  have hBridge25 : q11EdgeS004G000082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082F00AtanIndex]
theorem q11EdgeS004G000082F00AtanRatio_exact : (q11EdgeS004G000082F00AtanReduced - (q11EdgeS004G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082F00AtanReduced * ((q11EdgeS004G000082F00AtanIndex : Rat) / 4)) = q11EdgeS004G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G000082F00AtanReduced = N3.frac (116217470230000000000) (585784656504694795581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343138626018779182324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 585784656504694795581) * (2343138626018779182324 : Int) = (-120914775584694795581 : Int) * 585784656504694795581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082F00AtanReduced - ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-120914775584694795581) (2343138626018779182324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (585784656504694795581 : Int) = (29054367557500000000 : Int) * 585784656504694795581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082F00AtanReduced * ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (585784656504694795581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 585784656504694795581 + (29054367557500000000 : Int) * 1) * (585784656504694795581 : Int) = (614839024062194795581 : Int) * 1 * 585784656504694795581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082F00AtanReduced * ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (614839024062194795581) (585784656504694795581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2343138626018779182324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (585784656504694795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2459356096248779182324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (614839024062194795581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-120914775584694795581 : Int) * 585784656504694795581 * (2459356096248779182324 : Int) = (-120914775584694795581 : Int) * 2343138626018779182324 * (614839024062194795581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F00AtanReduced - ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F00AtanReduced * ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120914775584694795581) (2459356096248779182324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082F00AtanRatio = N3.frac (-120914775584694795581) (2459356096248779182324) := rfl
  have hInt35 : (2459356096248779182324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2459356096248779182324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-120914775584694795581 : Int) * 2459356096248779182324 = (-120914775584694795581 : Int) * 2459356096248779182324 := rfl
  have hBridge38 : ((q11EdgeS004G000082F00AtanReduced - ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F00AtanReduced * ((q11EdgeS004G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082F00AtanDown_exact : rdn q11EdgeS004G000082F00AtanRatio = q11EdgeS004G000082F00AtanDown := by
  have hBridge1 : q11EdgeS004G000082F00AtanRatio = N3.frac (-120914775584694795581) (2459356096248779182324) := rfl
  have hInt2 : 0 < (2459356096248779182324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-54057727520 : Int) * 2459356096248779182324 ≤ (-120914775584694795581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369882329298310698624 rfl
  have hInt4 : (-120914775584694795581 : Int) * 1099511627776 < ((-54057727520 : Int)+1) * 2459356096248779182324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089473766950468483699 rfl
  have hBridge5 : (rdn q11EdgeS004G000082F00AtanRatio) = N3.frac (-54057727520) 1099511627776 := root129_rdn_cert (-54057727520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54057727520 : Int) * 34359738368 = (-1689303985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082F00AtanRatio) = q11EdgeS004G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082F00AtanUp_exact : rup q11EdgeS004G000082F00AtanRatio = q11EdgeS004G000082F00AtanUp := by
  have hBridge1 : q11EdgeS004G000082F00AtanRatio = N3.frac (-120914775584694795581) (2459356096248779182324) := rfl
  have hInt2 : 0 < (2459356096248779182324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-54057727519 : Int)-1) * 2459356096248779182324 < (-120914775584694795581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369882329298310698623 rfl
  have hInt4 : (-120914775584694795581 : Int) * 1099511627776 ≤ (-54057727519 : Int) * 2459356096248779182324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2089473766950468483700 rfl
  have hBridge5 : (rup q11EdgeS004G000082F00AtanRatio) = N3.frac (-54057727519) 1099511627776 := root129_rup_cert (-54057727519 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F00AtanUp = N3.frac (-54057727519) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-54057727519 : Int) * 1099511627776 = (-54057727519 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082F00AtanRatio) = q11EdgeS004G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082F00AtanH0 : Rat := ((1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457 : Rat) / (693 * 2 ^ 350))
def q11EdgeS004G000082F00AtanH1 : Rat := ((448106790196060311295519847460592899734382915558309978388415501451510716825600658982591 : Rat) / (693 * 2 ^ 280))
def q11EdgeS004G000082F00AtanH2 : Rat := ((1138369468180106824077878759024832415742211842971347546655405254757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS004G000082F00AtanH3 : Rat := ((137726952439203154603546229191925384799382399 : Rat) / (693 * 2 ^ 140))
def q11EdgeS004G000082F00AtanH4 : Rat := ((12960824096307892415639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F00AtanP1 : Rat := ((2853747953736880225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G000082F00AtanP2 : Rat := ((8143877383457431076942851315996050625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G000082F00AtanP3 : Rat := ((23240573418525702197158770530906726217050836508661390625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G000082F00AtanP4 : Rat := ((66322738836789453892801682421897142365378176252363929509167760597562890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G000082F00AtanP5 : Rat := ((189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G000082F00AtanP6 : Rat := ((540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G000082F00AtanH6_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 6 0 = q11EdgeS004G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082F00AtanH5_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 5 1 = q11EdgeS004G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2853747953736880225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH6)) = q11EdgeS004G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 5 0 q11EdgeS004G000082F00AtanH6 q11EdgeS004G000082F00AtanH5 q11EdgeS004G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27942187335a38fc : q11EdgeS004G000082F00AtanH4 = N3.frac (12960824096307892415639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanH4_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 4 2 = q11EdgeS004G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH4 = N3.frac (12960824096307892415639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_27942187335a38fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2853747953736880225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-2853747953736880225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH5) = N3.frac (-2853747953736880225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-2853747953736880225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12960824096307892415639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH5)) = N3.frac (12960824096307892415639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12960824096307892415639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12960824096307892415639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH5)) = q11EdgeS004G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 4 1 q11EdgeS004G000082F00AtanH5 q11EdgeS004G000082F00AtanH4 q11EdgeS004G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ac876c1837aa2f0 : q11EdgeS004G000082F00AtanH3 = N3.frac (137726952439203154603546229191925384799382399) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanH3_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 3 3 = q11EdgeS004G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH3 = N3.frac (137726952439203154603546229191925384799382399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3ac876c1837aa2f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH4 = N3.frac (12960824096307892415639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_27942187335a38fc
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2853747953736880225 : Int) * (12960824096307892415639 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-36986925243582297815146802869478859838775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH4) = N3.frac (-36986925243582297815146802869478859838775) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-36986925243582297815146802869478859838775 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137726952439203154603546229191925384799382399 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH4)) = N3.frac (137726952439203154603546229191925384799382399) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137726952439203154603546229191925384799382399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137726952439203154603546229191925384799382399 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH4)) = q11EdgeS004G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 3 2 q11EdgeS004G000082F00AtanH4 q11EdgeS004G000082F00AtanH3 q11EdgeS004G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1ff249167bc422c : q11EdgeS004G000082F00AtanH2 = N3.frac (1138369468180106824077878759024832415742211842971347546655405254757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanH2_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 2 4 = q11EdgeS004G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH2 = N3.frac (1138369468180106824077878759024832415742211842971347546655405254757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a1ff249167bc422c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH3 = N3.frac (137726952439203154603546229191925384799382399) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3ac876c1837aa2f0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2853747953736880225 : Int) * (137726952439203154603546229191925384799382399 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-393038008697792627102976897482296842164822382544659729036159775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH3) = N3.frac (-393038008697792627102976897482296842164822382544659729036159775) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-393038008697792627102976897482296842164822382544659729036159775 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1138369468180106824077878759024832415742211842971347546655405254757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH3)) = N3.frac (1138369468180106824077878759024832415742211842971347546655405254757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1138369468180106824077878759024832415742211842971347546655405254757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1138369468180106824077878759024832415742211842971347546655405254757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH3)) = q11EdgeS004G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 2 3 q11EdgeS004G000082F00AtanH3 q11EdgeS004G000082F00AtanH2 q11EdgeS004G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aecb2af681e38b0c : q11EdgeS004G000082F00AtanH1 = N3.frac (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591) (((693 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanH1_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 1 5 = q11EdgeS004G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH1 = N3.frac (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aecb2af681e38b0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH2 = N3.frac (1138369468180106824077878759024832415742211842971347546655405254757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a1ff249167bc422c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2853747953736880225 : Int) * (1138369468180106824077878759024832415742211842971347546655405254757 : Int) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (-649723908083104086875853015639967700013064262734251020753165198176173056802504096065 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH2) = N3.frac (-649723908083104086875853015639967700013064262734251020753165198176173056802504096065) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 280 : Nat) : Int) + (-649723908083104086875853015639967700013064262734251020753165198176173056802504096065 : Int) * 3) * (((693 * 2 ^ 280 : Nat) : Int) : Int) = (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591 : Int) * 3 * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH2)) = N3.frac (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591) (((693 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591 : Int) * ((693 * 2 ^ 280 : Nat) : Int) = (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591 : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH2)) = q11EdgeS004G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 1 4 q11EdgeS004G000082F00AtanH2 q11EdgeS004G000082F00AtanH1 q11EdgeS004G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2f3f738e93c5f89 : q11EdgeS004G000082F00AtanH0 = N3.frac (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457) (((693 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanH0_exact : hsum (-q11EdgeS004G000082F00AtanDown ^ 2) 0 6 = q11EdgeS004G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge8 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (-2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F00AtanH0 = N3.frac (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d2f3f738e93c5f89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F00AtanH1 = N3.frac (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591) (((693 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_aecb2af681e38b0c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2853747953736880225 : Int) * (448106790196060311295519847460592899734382915558309978388415501451510716825600658982591 : Int) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (-1278783835577608614407833259062551942472056863582373476018178433675317989001697582171380028237462927162975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH1) = N3.frac (-1278783835577608614407833259062551942472056863582373476018178433675317989001697582171380028237462927162975) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 350 : Nat) : Int) + (-1278783835577608614407833259062551942472056863582373476018178433675317989001697582171380028237462927162975 : Int) * 1) * (((693 * 2 ^ 350 : Nat) : Int) : Int) = (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457 : Int) * 1 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH1)) = N3.frac (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457) (((693 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457 : Int) * ((693 * 2 ^ 350 : Nat) : Int) = (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457 : Int) * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F00AtanDown ^ 2)) * q11EdgeS004G000082F00AtanH1)) = q11EdgeS004G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F00AtanDown ^ 2) 0 5 q11EdgeS004G000082F00AtanH1 q11EdgeS004G000082F00AtanH0 q11EdgeS004G000082F00AtanH1_exact hBridge33
theorem q11EdgeS004G000082F00AtanP0_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9d410489cc91a23 : q11EdgeS004G000082F00AtanP1 = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP1_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP1 = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d9d410489cc91a23
  have hBridge2 : q11EdgeS004G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP0 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2853747953736880225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2853747953736880225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP0 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 0 q11EdgeS004G000082F00AtanP0 q11EdgeS004G000082F00AtanP1 q11EdgeS004G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2113787e1ae4f472 : q11EdgeS004G000082F00AtanP2 = N3.frac (8143877383457431076942851315996050625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP2_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP2 = N3.frac (8143877383457431076942851315996050625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2113787e1ae4f472
  have hBridge2 : q11EdgeS004G000082F00AtanP1 = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_d9d410489cc91a23
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2853747953736880225 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8143877383457431076942851315996050625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP1 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (8143877383457431076942851315996050625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8143877383457431076942851315996050625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8143877383457431076942851315996050625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP1 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 1 q11EdgeS004G000082F00AtanP1 q11EdgeS004G000082F00AtanP2 q11EdgeS004G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d8e0a20d683f209 : q11EdgeS004G000082F00AtanP3 = N3.frac (23240573418525702197158770530906726217050836508661390625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP3_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP3 = N3.frac (23240573418525702197158770530906726217050836508661390625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8d8e0a20d683f209
  have hBridge2 : q11EdgeS004G000082F00AtanP2 = N3.frac (8143877383457431076942851315996050625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_2113787e1ae4f472
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8143877383457431076942851315996050625 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (23240573418525702197158770530906726217050836508661390625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP2 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (23240573418525702197158770530906726217050836508661390625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23240573418525702197158770530906726217050836508661390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (23240573418525702197158770530906726217050836508661390625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP2 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 2 q11EdgeS004G000082F00AtanP2 q11EdgeS004G000082F00AtanP3 q11EdgeS004G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e51692092d55d21a : q11EdgeS004G000082F00AtanP4 = N3.frac (66322738836789453892801682421897142365378176252363929509167760597562890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP4_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP4 = N3.frac (66322738836789453892801682421897142365378176252363929509167760597562890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e51692092d55d21a
  have hBridge2 : q11EdgeS004G000082F00AtanP3 = N3.frac (23240573418525702197158770530906726217050836508661390625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8d8e0a20d683f209
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23240573418525702197158770530906726217050836508661390625 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (66322738836789453892801682421897142365378176252363929509167760597562890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP3 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (66322738836789453892801682421897142365378176252363929509167760597562890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66322738836789453892801682421897142365378176252363929509167760597562890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (66322738836789453892801682421897142365378176252363929509167760597562890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP3 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 3 q11EdgeS004G000082F00AtanP3 q11EdgeS004G000082F00AtanP4 q11EdgeS004G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53cbf5ae7e099075 : q11EdgeS004G000082F00AtanP5 = N3.frac (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP5_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP5 = N3.frac (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_53cbf5ae7e099075
  have hBridge2 : q11EdgeS004G000082F00AtanP4 = N3.frac (66322738836789453892801682421897142365378176252363929509167760597562890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_e51692092d55d21a
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66322738836789453892801682421897142365378176252363929509167760597562890625 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP4 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP4 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 4 q11EdgeS004G000082F00AtanP4 q11EdgeS004G000082F00AtanP5 q11EdgeS004G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7fae9f9e3bfaa271 : q11EdgeS004G000082F00AtanP6 = N3.frac (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanP6_exact : (q11EdgeS004G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G000082F00AtanP6 = N3.frac (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7fae9f9e3bfaa271
  have hBridge2 : q11EdgeS004G000082F00AtanP5 = N3.frac (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_53cbf5ae7e099075
  have hBridge3 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1689303985 : Int) * (-1689303985 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2853747953736880225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F00AtanDown ^ 2) = (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanDown) := pow_two q11EdgeS004G000082F00AtanDown
  have hBridge10 : (q11EdgeS004G000082F00AtanDown ^ 2) = N3.frac (2853747953736880225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189268380241713419855240333708599882025173659744113677974755380697488834901734917920400390625 : Int) * (2853747953736880225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F00AtanP5 * (q11EdgeS004G000082F00AtanDown ^ 2)) = N3.frac (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F00AtanP5 * (q11EdgeS004G000082F00AtanDown ^ 2)) = q11EdgeS004G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F00AtanDown ^ 2) 5 q11EdgeS004G000082F00AtanP5 q11EdgeS004G000082F00AtanP6 q11EdgeS004G000082F00AtanP5_exact hBridge19
def q11EdgeS004G000082F00AtanSeries : QI := ⟨((-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365 : Rat) / (9009 * 2 ^ 455)), ((-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203 : Rat) / (9009 * 2 ^ 455))⟩
def q11EdgeS004G000082F00AtanShifted : QI := ⟨((78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G000082F00AtanPositive : QI := ⟨((549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Rat) / (4295825958251953125 * 2 ^ 455)), ((549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS004G000082F00AtanValue : QI := ⟨((184541769 : Rat) / 134217728), ((755883085825 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b1041cdc40a599e3 : q11EdgeS004G000082F00AtanSeries.lo = N3.frac (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8406e2551d9f3049 : q11EdgeS004G000082F00AtanSeries.hi = N3.frac (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203) (((9009 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanSeries_exact : atser q11EdgeS004G000082F00AtanRatio = q11EdgeS004G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082F00AtanRatio q11EdgeS004G000082F00AtanDown q11EdgeS004G000082F00AtanUp q11EdgeS004G000082F00AtanH0 q11EdgeS004G000082F00AtanP6 q11EdgeS004G000082F00AtanSeries
    q11EdgeS004G000082F00AtanDown_exact q11EdgeS004G000082F00AtanUp_exact q11EdgeS004G000082F00AtanH0_exact q11EdgeS004G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00AtanDown = N3.frac (-1689303985) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G000082F00AtanUp = N3.frac (-54057727519) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F00AtanH0 = N3.frac (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457) (((693 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_d2f3f738e93c5f89
  have hBridge7 : q11EdgeS004G000082F00AtanP6 = N3.frac (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_7fae9f9e3bfaa271
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1689303985 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1689303984 rfl
  have hBridge11 : q11EdgeS004G000082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-1689303985 : Int) * (1588115757045541948931891047185283698029547480630036445274130887261462235140318274410351477277079637855191457 : Int) * (((693 * 2 ^ 385 : Nat) : Int) : Int) = (-2682810277018325840815310039595922784436851206775030877696823725262373890749546695129730275814807581391131781248056145 : Int) * 34359738368 * ((693 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) = N3.frac (-2682810277018325840815310039595922784436851206775030877696823725262373890749546695129730275814807581391131781248056145) (((693 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082F00AtanDown) = N3.frac (1689303985) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1689303985) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1689303985 : Int) * (540124252821883443742420997852402776357648991465966334376075282792809764089507207761343910894035312558837890625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) = N3.frac (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat)) = N3.frac (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-2682810277018325840815310039595922784436851206775030877696823725262373890749546695129730275814807581391131781248056145 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) - (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat))) = N3.frac (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-2682810277018325840815310039595922784436851206775030877696823725262373890749546695129730275814807581391131781248056145 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (912434052687155196719595105219740451926040226514687920537346463881895463823314422757461197628778766236365395601806640625 : Int) * ((693 * 2 ^ 385 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (-41174943329291101760706573992953518891167752679256930127026307043508728503041345123253310586349589110912415343471376575609688953808173673115 : Int) * ((693 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) + (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat))) = N3.frac (-41174943329291101760706573992953518891167752679256930127026307043508728503041345123253310586349589110912415343471376575609688953808173673115) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-54057727519 : Int) * 34359738368 - (-1689303985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS004G000082F00AtanUp - q11EdgeS004G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-41174943329291101760706573992953518891167752679256930127026307043508728503041345123253310586349589110912415343471376575609688953808173673115 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 455 : Nat) : Int)) * (((9009 * 2 ^ 455 : Nat) : Int) : Int) = (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) + (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F00AtanUp - q11EdgeS004G000082F00AtanDown)) = N3.frac (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203) (((9009 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082F00AtanSeries.lo = N3.frac (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b1041cdc40a599e3
  have hBridge53 : q11EdgeS004G000082F00AtanSeries.hi = N3.frac (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8406e2551d9f3049
  have hInt54 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) - (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat))) = q11EdgeS004G000082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) = (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082F00AtanDown * q11EdgeS004G000082F00AtanH0) + (((-q11EdgeS004G000082F00AtanDown) * q11EdgeS004G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F00AtanUp - q11EdgeS004G000082F00AtanDown)) = q11EdgeS004G000082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_38030409f412616f : q11EdgeS004G000082F00AtanShifted.lo = N3.frac (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5df40c4a8d76cd32 : q11EdgeS004G000082F00AtanShifted.hi = N3.frac (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanShifted_exact : atanS q11EdgeS004G000082F00AtanReduced = q11EdgeS004G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082F00AtanReduced q11EdgeS004G000082F00AtanRatio q11EdgeS004G000082F00AtanIndex q11EdgeS004G000082F00AtanSeries q11EdgeS004G000082F00AtanShifted
    q11EdgeS004G000082F00AtanIndex_exact q11EdgeS004G000082F00AtanRatio_exact q11EdgeS004G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082F00AtanSeries.lo = N3.frac (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b1041cdc40a599e3
  have hBridge9 : q11EdgeS004G000082F00AtanSeries.hi = N3.frac (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203) (((9009 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_8406e2551d9f3049
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (-41174943329291103025340171017350621544526568513817196496518060992866186367803544063560423445463379052753635256958746579212127257912177579365 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082F00AtanSeries.lo) = N3.frac (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 455 : Nat) : Int) + (-41174943328528803748184161240574919849879146689136725610056680226928197175473073536277575685288580522515436783318807074280609218132904258203 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082F00AtanSeries.hi) = N3.frac (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082F00AtanShifted.lo = N3.frac (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38030409f412616f
  have hBridge21 : q11EdgeS004G000082F00AtanShifted.hi = N3.frac (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5df40c4a8d76cd32
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082F00AtanSeries.lo) = q11EdgeS004G000082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082F00AtanSeries.hi) = q11EdgeS004G000082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6228df2763194d35 : q11EdgeS004G000082F00AtanPositive.lo = N3.frac (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3063434324a85f78 : q11EdgeS004G000082F00AtanPositive.hi = N3.frac (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F00AtanPositive_exact : atanP q11EdgeS004G000082F00AtanMagnitude = q11EdgeS004G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082F00AtanMagnitude q11EdgeS004G000082F00AtanReduced q11EdgeS004G000082F00AtanShifted q11EdgeS004G000082F00AtanPositive
    q11EdgeS004G000082F00AtanReduced_exact q11EdgeS004G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00AtanMagnitude = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (585784656504694795581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 469567186274694795580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082F00AtanShifted.lo = N3.frac (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_38030409f412616f
  have hBridge24 : q11EdgeS004G000082F00AtanShifted.hi = N3.frac (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5df40c4a8d76cd32
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (78275336055768324857409108626177360660347846794857721064224612791197829658138403647306446816486480508848012054586559559520854201275013651067708490128121769 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F00AtanShifted.hi) = N3.frac (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (78275336055404832235590413160148404700670680084906412195788123089613684310528925412245777454939067343566198338334568635048728725196078298554002957160325207 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F00AtanShifted.lo) = N3.frac (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082F00AtanPositive.lo = N3.frac (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6228df2763194d35
  have hBridge46 : q11EdgeS004G000082F00AtanPositive.hi = N3.frac (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3063434324a85f78
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F00AtanShifted.hi) = q11EdgeS004G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F00AtanShifted.lo) = q11EdgeS004G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082F00AtanValue_exact : atanI q11EdgeS004G000082F00AtanArgument = q11EdgeS004G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082F00AtanArgument q11EdgeS004G000082F00AtanMagnitude q11EdgeS004G000082F00AtanPositive q11EdgeS004G000082F00AtanValue
    q11EdgeS004G000082F00AtanMagnitude_exact q11EdgeS004G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00AtanArgument = N3.frac (585784656504694795581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (585784656504694795581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585784656504694795581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F00AtanPositive.lo = N3.frac (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6228df2763194d35
  have hBridge10 : q11EdgeS004G000082F00AtanPositive.hi = N3.frac (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3063434324a85f78
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1511766171648 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61223339228621530881087079233955971710019886796828618209227222226266873214947754255327410067674988217948909997649266162894128807679464687144883527285211136 rfl
  have hInt13 : (549514936469079906803065874915015222814461106651514391496647096849689112414849108162638328953774636791621405721371377332684899536563784050691371296749953111 : Int) * 1099511627776 < ((1511766171648 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 338440361160729206237983854925164685638121898996143086202146386441847100577386345552146660725800107127321448715171290294821522197703191312855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS004G000082F00AtanPositive.lo) = N3.frac (1511766171648) 1099511627776 := root129_rdn_cert (1511766171648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1511766171650 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61224005336885048054717392777168840830678551428418885792466898830320245994039871640485600183956740743743188465929529702931407864798772347503588781512982527 rfl
  have hInt17 : (549514936469443399426882888882990932459733628032261303651824295480238116284515454441039568184283720455940589791590743733883376806206822185493655084744662953 : Int) * 1099511627776 ≤ (1511766171650 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 338439695052465689064353541381951816517463234364552818618906709837793727798294228166988470609518354601527170246891026754784243140583883652496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS004G000082F00AtanPositive.hi) = N3.frac (1511766171650) 1099511627776 := root129_rup_cert (1511766171650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082F00AtanValue.lo = N3.frac (184541769) (134217728) := rfl
  have hBridge20 : q11EdgeS004G000082F00AtanValue.hi = N3.frac (755883085825) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511766171648 : Int) * 134217728 = (184541769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082F00AtanPositive.lo) = q11EdgeS004G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511766171650 : Int) * 549755813888 = (755883085825 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082F00AtanPositive.hi) = q11EdgeS004G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082F00 : EV := ⟨⟨((920743708037 : Rat) / 1099511627776), ((460371854021 : Rat) / 549755813888)⟩, ⟨((2268373861075 : Rat) / 2199023255552), ((2268373861077 : Rat) / 2199023255552)⟩, ⟨((184541769 : Rat) / 134217728), ((755883085825 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G000082F00AtU_exact : edge q11EdgeS004G000082F00U q11EdgeS004G000082Y = q11EdgeS004G000082F00 := by
  refine q11Edge082_exact q11EdgeS004G000082F00U q11EdgeS004G000082Y q11EdgeS004G000082F00LogArgument q11EdgeS004G000082F00AtanArgument q11EdgeS004G000082F00LogValue q11EdgeS004G000082F00AtanValue q11EdgeS004G000082F00
    q11EdgeS004G000082F00LogArgument_exact q11EdgeS004G000082F00AtanArgument_exact q11EdgeS004G000082F00LogValue_exact q11EdgeS004G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F00U = N3.frac (585784656504694795581) (212877805902500845000) := rfl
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
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (585784656504694795581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585784656504694795581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082F00LogValue.lo = N3.frac (2268373861075) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082F00LogValue.hi = N3.frac (2268373861077) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2268373861075 : Int) * (2199023255552 : Int) = (2268373861075 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) = N3.frac (2268373861075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2268373861077 : Int) * (2199023255552 : Int) = (2268373861077 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) = N3.frac (2268373861077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082F00AtanValue.lo = N3.frac (184541769) (134217728) := rfl
  have hBridge37 : q11EdgeS004G000082F00AtanValue.hi = N3.frac (755883085825) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2268373861075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (69350605523 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (69350605523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (585784656504694795581 : Int) * (69350605523 : Int) * (468123245770484169670330941440000 : Int) = (40624520634683144765849054593863 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (40624520634683144765849054593863) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (44643711640404145209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (184541769 : Int) * (44643711640404145209344 : Int) = (33510902413982870109375 : Int) * 42575561180500169 * 134217728 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.lo) = N3.frac (33510902413982870109375) (44643711640404145209344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (44643711640404145209344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((40624520634683144765849054593863 : Int) * 44643711640404145209344 + (33510902413982870109375 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (392011800731128164843929054593863 : Int) * 468123245770484169670330941440000 * 44643711640404145209344 := rfl
  have hBridge57 : ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.lo)) = N3.frac (392011800731128164843929054593863) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2268373861077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (69350605525 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (69350605525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18724929830819366786813237657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (585784656504694795581 : Int) * (69350605525 : Int) * (18724929830819366786813237657600 : Int) = (1624980825434188563154337767401 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (1624980825434188563154337767401) (18724929830819366786813237657600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (755883085825 : Int) * (182860642879095378777473024 : Int) = (137260656287855425765234375 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.hi) = N3.frac (137260656287855425765234375) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18724929830819366786813237657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18724929830819366786813237657600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1624980825434188563154337767401 : Int) * 182860642879095378777473024 + (137260656287855425765234375 : Int) * 18724929830819366786813237657600) * (18724929830819366786813237657600 : Int) = (15680472029310584161514337767401 : Int) * 18724929830819366786813237657600 * 182860642879095378777473024 := rfl
  have hBridge77 : ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.hi)) = N3.frac (15680472029310584161514337767401) (18724929830819366786813237657600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (920743708037 : Int) * 468123245770484169670330941440000 ≤ (392011800731128164843929054593863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252204009358528921560373356658688 rfl
  have hInt80 : (392011800731128164843929054593863 : Int) * 1099511627776 < ((920743708037 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215919236411955248109957584781311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.lo))) = N3.frac (920743708037) 1099511627776 := root129_rdn_cert (920743708037 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18724929830819366786813237657600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((920743708042 : Int)-1) * 18724929830819366786813237657600 < (15680472029310584161514337767401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7159797926013629194546054168575 rfl
  have hInt84 : (15680472029310584161514337767401 : Int) * 1099511627776 ≤ (920743708042 : Int) * 18724929830819366786813237657600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11565131904805737592267183489024 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.hi))) = N3.frac (920743708042) 1099511627776 := root129_rup_cert (920743708042 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082F00.g.lo = N3.frac (920743708037) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (920743708037 : Int) * 1099511627776 = (920743708037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.lo))) = q11EdgeS004G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082F00.g.hi = N3.frac (460371854021) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (920743708042 : Int) * 549755813888 = (460371854021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F00AtanValue.hi))) = q11EdgeS004G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082F00.l.lo = N3.frac (2268373861075) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2268373861075 : Int) * 2199023255552 = (2268373861075 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.lo) = q11EdgeS004G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082F00.l.hi = N3.frac (2268373861077) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2268373861077 : Int) * 2199023255552 = (2268373861077 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F00LogValue.hi) = q11EdgeS004G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082F00.a.lo = N3.frac (184541769) (134217728) := rfl
  have hInt107 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (184541769 : Int) * 134217728 = (184541769 : Int) * 134217728 := rfl
  have hBridge110 : q11EdgeS004G000082F00AtanValue.lo = q11EdgeS004G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082F00.a.hi = N3.frac (755883085825) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (755883085825 : Int) * 549755813888 = (755883085825 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G000082F00AtanValue.hi = q11EdgeS004G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082F00_exact : edge (q11EdgeS004G000082X + frequencyEdge 0) q11EdgeS004G000082Y = q11EdgeS004G000082F00 := by
  rw [q11EdgeS004G000082F00U_exact]
  exact q11EdgeS004G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
