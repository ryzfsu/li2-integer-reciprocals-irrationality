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
def q11EdgeS004G000082P06U : Rat := ((266467947650943528081 : Rat) / 212877805902500845000)
def q11EdgeS004G000082P06LogArgument : Rat := ((84511667511966916757989316164539635542561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082P06AtanArgument : Rat := ((266467947650943528081 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082P06U_exact : q11EdgeS004G000082X - pinnedEdge 6 = q11EdgeS004G000082P06U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 32 - (32 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (266467947650943528081 : Int) * 212877805902500845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G000082X - pinnedEdge 6) = N3.frac (266467947650943528081) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082P06U = N3.frac (266467947650943528081) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (266467947650943528081 : Int) * 212877805902500845000 = (266467947650943528081 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X - pinnedEdge 6) = q11EdgeS004G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082P06LogArgument_exact : q11EdgeS004G000082P06U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082P06LogArgument := by
  have hBridge1 : q11EdgeS004G000082P06U = N3.frac (266467947650943528081) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266467947650943528081 : Int) * (266467947650943528081 : Int) * (45316960245862823602998225225714025000000 : Int) = (71005167125305980505089316164539635542561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082P06U * q11EdgeS004G000082P06U) = N3.frac (71005167125305980505089316164539635542561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06U ^ 2) = (q11EdgeS004G000082P06U * q11EdgeS004G000082P06U) := pow_two q11EdgeS004G000082P06U
  have hBridge8 : (q11EdgeS004G000082P06U ^ 2) = N3.frac (71005167125305980505089316164539635542561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((71005167125305980505089316164539635542561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082P06U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082P06LogArgument = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 = (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082P06U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082P06AtanArgument_exact : q11EdgeS004G000082P06U / q11EdgeS004G000082Y = q11EdgeS004G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G000082P06U = N3.frac (266467947650943528081) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (266467947650943528081 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (266467947650943528081 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082P06U / q11EdgeS004G000082Y) = N3.frac (266467947650943528081) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082P06AtanArgument = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266467947650943528081 : Int) * 116217470230000000000 = (266467947650943528081 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082P06U / q11EdgeS004G000082Y) = q11EdgeS004G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082P06LogK : Int := 1
def q11EdgeS004G000082P06LogDown : Rat := ((512620223245 : Rat) / 549755813888)
def q11EdgeS004G000082P06LogUp : Rat := ((1025240446491 : Rat) / 1099511627776)
def q11EdgeS004G000082P06LogY : Rat := ((-37135590643 : Rat) / 1062376037133)
theorem q11EdgeS004G000082P06LogK_exact : logRed q11EdgeS004G000082P06LogArgument = q11EdgeS004G000082P06LogK := by
  have hBridge1 : q11EdgeS004G000082P06LogArgument = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17064609856153605411176761288688852955041 : Int) * 84511667511966916757989316164539635542561 + (-31823816658495928976916908615139342492007 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082P06LogArgument.num = (84511667511966916757989316164539635542561 : Int) ∧ q11EdgeS004G000082P06LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (17064609856153605411176761288688852955041) (-31823816658495928976916908615139342492007) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 84511667511966916757989316164539635542561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (84511667511966916757989316164539635542561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 84511667511966916757989316164539635542561 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (84511667511966916757989316164539635542561 : Int) * 1 * (45316960245862823602998225225714025000000 : Int) = (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082P06LogArgument / pow2z (0 : Int)) = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt41 : (4 : Int) * 45316960245862823602998225225714025000000 < (84511667511966916757989316164539635542561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72267161552449455861975047590762806627682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 84511667511966916757989316164539635542561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082P06LogArgument (0) he hBridge42
theorem q11EdgeS004G000082P06LogDown_exact : rdn (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK) = q11EdgeS004G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogArgument = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90633920491725647205996450451428050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84511667511966916757989316164539635542561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK) = N3.frac (84511667511966916757989316164539635542561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90633920491725647205996450451428050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1025240446490 : Int) * 90633920491725647205996450451428050000000 ≤ (84511667511966916757989316164539635542561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70877711976703802712827684960985537774336 rfl
  have hInt18 : (84511667511966916757989316164539635542561 : Int) * 1099511627776 < ((1025240446490 : Int)+1) * 90633920491725647205996450451428050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19756208515021844493168765490442512225663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK)) = N3.frac (1025240446490) 1099511627776 := root129_rdn_cert (1025240446490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P06LogDown = N3.frac (512620223245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025240446490 : Int) * 549755813888 = (512620223245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK)) = q11EdgeS004G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P06LogUp_exact : rup (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK) = q11EdgeS004G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogArgument = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (90633920491725647205996450451428050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84511667511966916757989316164539635542561 : Int) * 1 * (90633920491725647205996450451428050000000 : Int) = (84511667511966916757989316164539635542561 : Int) * 45316960245862823602998225225714025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK) = N3.frac (84511667511966916757989316164539635542561) (90633920491725647205996450451428050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90633920491725647205996450451428050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1025240446491 : Int)-1) * 90633920491725647205996450451428050000000 < (84511667511966916757989316164539635542561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70877711976703802712827684960985537774335 rfl
  have hInt18 : (84511667511966916757989316164539635542561 : Int) * 1099511627776 ≤ (1025240446491 : Int) * 90633920491725647205996450451428050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19756208515021844493168765490442512225664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK)) = N3.frac (1025240446491) 1099511627776 := root129_rup_cert (1025240446491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082P06LogUp = N3.frac (1025240446491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025240446491 : Int) * 1099511627776 = (1025240446491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082P06LogArgument / pow2z q11EdgeS004G000082P06LogK)) = q11EdgeS004G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082P06LogY_exact : logCoordinate q11EdgeS004G000082P06LogDown = q11EdgeS004G000082P06LogY := by
  have hBridge1 : q11EdgeS004G000082P06LogDown = N3.frac (512620223245) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((512620223245 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-37135590643 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082P06LogDown - (1 : Rat)) = N3.frac (-37135590643) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((512620223245 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1062376037133 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082P06LogDown + (1 : Rat)) = N3.frac (1062376037133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-37135590643 : Int) * 549755813888 * (1062376037133 : Int) = (-37135590643 : Int) * 549755813888 * (1062376037133 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082P06LogDown - (1 : Rat)) / (q11EdgeS004G000082P06LogDown + (1 : Rat))) = N3.frac (-37135590643) (1062376037133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082P06LogDown = ((q11EdgeS004G000082P06LogDown - (1 : Rat)) / (q11EdgeS004G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082P06LogDown = N3.frac (-37135590643) (1062376037133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt23 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-37135590643 : Int) * 1062376037133 = (-37135590643 : Int) * 1062376037133 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082P06LogDown = q11EdgeS004G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082P06LogH0 : Rat := ((235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476 : Rat) / 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955)
def q11EdgeS004G000082P06LogH1 : Rat := ((69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529 : Rat) / 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595)
def q11EdgeS004G000082P06LogH2 : Rat := ((36933315732426908542034469193663395772823762556708909614908669952652149536 : Rat) / 184505396075929549568552499413631785129789965604286088948527822434619470355)
def q11EdgeS004G000082P06LogH3 : Rat := ((4675170346145824542687682775888044378232951820557 : Rat) / 32695089861584067713445025130437001981199927535839)
def q11EdgeS004G000082P06LogH4 : Rat := ((460277139105564132068060 : Rat) / 4138357095672863781152193)
def q11EdgeS004G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P06LogP1 : Rat := ((1379052092404469153449 : Rat) / 1128642844274417394859689)
def q11EdgeS004G000082P06LogP2 : Rat := ((1901784673565144528590220226707750708595601 : Rat) / 1273834669931846794030325654432610466799997176721)
def q11EdgeS004G000082P06LogP3 : Rat := ((2622660133382762897393873830614258439820206730479884624155377849 : Rat) / 1437704385007243243391318177249078845167194537176255238559957057932099769)
def q11EdgeS004G000082P06LogP4 : Rat := ((3616784944607283334324770587890233343049976126363747582901478595169227323225756551201 : Rat) / 1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841)
def q11EdgeS004G000082P06LogP5 : Rat := ((4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249 : Rat) / 1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449)
def q11EdgeS004G000082P06LogP6 : Rat := ((6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801 : Rat) / 2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361)
theorem q11EdgeS004G000082P06LogH6_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 6 0 = q11EdgeS004G000082P06LogH6 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082P06LogH5_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 5 1 = q11EdgeS004G000082P06LogH5 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1128642844274417394859689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH6)) = q11EdgeS004G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 5 0 q11EdgeS004G000082P06LogH6 q11EdgeS004G000082P06LogH5 q11EdgeS004G000082P06LogH6_exact hBridge32
theorem q11EdgeS004G000082P06LogH4_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 4 2 = q11EdgeS004G000082P06LogH4 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH4 = N3.frac (460277139105564132068060) (4138357095672863781152193) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12415071287018591343456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (1 : Int) * (12415071287018591343456579 : Int) = (1379052092404469153449 : Int) * 1128642844274417394859689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH5) = N3.frac (1379052092404469153449) (12415071287018591343456579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12415071287018591343456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4138357095672863781152193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12415071287018591343456579 + (1379052092404469153449 : Int) * 9) * (4138357095672863781152193 : Int) = (460277139105564132068060 : Int) * 9 * 12415071287018591343456579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH5)) = N3.frac (460277139105564132068060) (4138357095672863781152193) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4138357095672863781152193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4138357095672863781152193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (460277139105564132068060 : Int) * 4138357095672863781152193 = (460277139105564132068060 : Int) * 4138357095672863781152193 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH5)) = q11EdgeS004G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 4 1 q11EdgeS004G000082P06LogH5 q11EdgeS004G000082P06LogH4 q11EdgeS004G000082P06LogH5_exact hBridge32
theorem q11EdgeS004G000082P06LogH3_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 3 3 = q11EdgeS004G000082P06LogH3 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH3 = N3.frac (4675170346145824542687682775888044378232951820557) (32695089861584067713445025130437001981199927535839) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH4 = N3.frac (460277139105564132068060) (4138357095672863781152193) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4138357095672863781152193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4670727123083438244777860732919571711599989647977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (460277139105564132068060 : Int) * (4670727123083438244777860732919571711599989647977 : Int) = (634746151769471129974577566924666661851738940 : Int) * 1128642844274417394859689 * 4138357095672863781152193 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH4) = N3.frac (634746151769471129974577566924666661851738940) (4670727123083438244777860732919571711599989647977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4670727123083438244777860732919571711599989647977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32695089861584067713445025130437001981199927535839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4670727123083438244777860732919571711599989647977 + (634746151769471129974577566924666661851738940 : Int) * 7) * (32695089861584067713445025130437001981199927535839 : Int) = (4675170346145824542687682775888044378232951820557 : Int) * 7 * 4670727123083438244777860732919571711599989647977 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH4)) = N3.frac (4675170346145824542687682775888044378232951820557) (32695089861584067713445025130437001981199927535839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32695089861584067713445025130437001981199927535839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32695089861584067713445025130437001981199927535839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4675170346145824542687682775888044378232951820557 : Int) * 32695089861584067713445025130437001981199927535839 = (4675170346145824542687682775888044378232951820557 : Int) * 32695089861584067713445025130437001981199927535839 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH4)) = q11EdgeS004G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 3 2 q11EdgeS004G000082P06LogH4 q11EdgeS004G000082P06LogH3 q11EdgeS004G000082P06LogH4_exact hBridge32
theorem q11EdgeS004G000082P06LogH2_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 2 4 = q11EdgeS004G000082P06LogH2 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH2 = N3.frac (36933315732426908542034469193663395772823762556708909614908669952652149536) (184505396075929549568552499413631785129789965604286088948527822434619470355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH3 = N3.frac (4675170346145824542687682775888044378232951820557) (32695089861584067713445025130437001981199927535839) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32695089861584067713445025130437001981199927535839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36901079215185909913710499882726357025957993120857217789705564486923894071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (4675170346145824542687682775888044378232951820557 : Int) * (36901079215185909913710499882726357025957993120857217789705564486923894071 : Int) = (6447303448199725664793862187407749373153887170338365040621093145651093 : Int) * 1128642844274417394859689 * 32695089861584067713445025130437001981199927535839 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH3) = N3.frac (6447303448199725664793862187407749373153887170338365040621093145651093) (36901079215185909913710499882726357025957993120857217789705564486923894071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36901079215185909913710499882726357025957993120857217789705564486923894071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184505396075929549568552499413631785129789965604286088948527822434619470355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36901079215185909913710499882726357025957993120857217789705564486923894071 + (6447303448199725664793862187407749373153887170338365040621093145651093 : Int) * 5) * (184505396075929549568552499413631785129789965604286088948527822434619470355 : Int) = (36933315732426908542034469193663395772823762556708909614908669952652149536 : Int) * 5 * 36901079215185909913710499882726357025957993120857217789705564486923894071 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH3)) = N3.frac (36933315732426908542034469193663395772823762556708909614908669952652149536) (184505396075929549568552499413631785129789965604286088948527822434619470355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184505396075929549568552499413631785129789965604286088948527822434619470355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184505396075929549568552499413631785129789965604286088948527822434619470355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36933315732426908542034469193663395772823762556708909614908669952652149536 : Int) * 184505396075929549568552499413631785129789965604286088948527822434619470355 = (36933315732426908542034469193663395772823762556708909614908669952652149536 : Int) * 184505396075929549568552499413631785129789965604286088948527822434619470355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH3)) = q11EdgeS004G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 2 3 q11EdgeS004G000082P06LogH3 q11EdgeS004G000082P06LogH2 q11EdgeS004G000082P06LogH3_exact hBridge32
theorem q11EdgeS004G000082P06LogH1_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 1 5 = q11EdgeS004G000082P06LogH1 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH1 = N3.frac (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529) (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH2 = N3.frac (36933315732426908542034469193663395772823762556708909614908669952652149536) (184505396075929549568552499413631785129789965604286088948527822434619470355) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184505396075929549568552499413631785129789965604286088948527822434619470355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (36933315732426908542034469193663395772823762556708909614908669952652149536 : Int) * (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) = (50932966340238227410344649773895887671275669824433362801061752214600454091117387147196078149664 : Int) * 1128642844274417394859689 * 184505396075929549568552499413631785129789965604286088948527822434619470355 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH2) = N3.frac (50932966340238227410344649773895887671275669824433362801061752214600454091117387147196078149664) (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 + (50932966340238227410344649773895887671275669824433362801061752214600454091117387147196078149664 : Int) * 3) * (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) = (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529 : Int) * 3 * 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH2)) = N3.frac (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529) (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529 : Int) * 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 = (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529 : Int) * 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH2)) = q11EdgeS004G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 1 4 q11EdgeS004G000082P06LogH2 q11EdgeS004G000082P06LogH1 q11EdgeS004G000082P06LogH2_exact hBridge32
theorem q11EdgeS004G000082P06LogH0_exact : hsum (q11EdgeS004G000082P06LogY ^ 2) 0 6 = q11EdgeS004G000082P06LogH0 := by
  have hBridge1 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt2 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge6 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge8 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082P06LogH0 = N3.frac (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476) (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082P06LogH1 = N3.frac (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529) (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595) := rfl
  have hInt19 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1379052092404469153449 : Int) * (69464497970045257193210924139382399260337191710349179987942808627490011044196062452972173651489529 : Int) * (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) = (95795161273416911955679557268824097604702214764081202406232018256010308272189982740683569597006703334316060952517735521 : Int) * 1128642844274417394859689 * 208240695011115056897401738468825510117997748121574239875425240625826231770314835197474932720019595 := rfl
  have hBridge23 : ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH1) = N3.frac (95795161273416911955679557268824097604702214764081202406232018256010308272189982740683569597006703334316060952517735521) (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 + (95795161273416911955679557268824097604702214764081202406232018256010308272189982740683569597006703334316060952517735521 : Int) * 1) * (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) = (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476 : Int) * 1 * 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH1)) = N3.frac (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476) (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476 : Int) * 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 = (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476 : Int) * 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082P06LogY ^ 2) * q11EdgeS004G000082P06LogH1)) = q11EdgeS004G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 0 5 q11EdgeS004G000082P06LogH1 q11EdgeS004G000082P06LogH0 q11EdgeS004G000082P06LogH1_exact hBridge32
theorem q11EdgeS004G000082P06LogP0_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P06LogP0 := by
  have hBridge1 : q11EdgeS004G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082P06LogP1_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P06LogP1 := by
  have hBridge1 : q11EdgeS004G000082P06LogP1 = N3.frac (1379052092404469153449) (1128642844274417394859689) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1379052092404469153449 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP0 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1379052092404469153449 : Int) * 1128642844274417394859689 = (1379052092404469153449 : Int) * 1128642844274417394859689 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP0 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 0 q11EdgeS004G000082P06LogP0 q11EdgeS004G000082P06LogP1 q11EdgeS004G000082P06LogP0_exact hBridge19
theorem q11EdgeS004G000082P06LogP2_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P06LogP2 := by
  have hBridge1 : q11EdgeS004G000082P06LogP2 = N3.frac (1901784673565144528590220226707750708595601) (1273834669931846794030325654432610466799997176721) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP1 = N3.frac (1379052092404469153449) (1128642844274417394859689) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1273834669931846794030325654432610466799997176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1379052092404469153449 : Int) * (1379052092404469153449 : Int) * (1273834669931846794030325654432610466799997176721 : Int) = (1901784673565144528590220226707750708595601 : Int) * 1128642844274417394859689 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP1 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (1901784673565144528590220226707750708595601) (1273834669931846794030325654432610466799997176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1273834669931846794030325654432610466799997176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1273834669931846794030325654432610466799997176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1901784673565144528590220226707750708595601 : Int) * 1273834669931846794030325654432610466799997176721 = (1901784673565144528590220226707750708595601 : Int) * 1273834669931846794030325654432610466799997176721 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP1 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 1 q11EdgeS004G000082P06LogP1 q11EdgeS004G000082P06LogP2 q11EdgeS004G000082P06LogP1_exact hBridge19
theorem q11EdgeS004G000082P06LogP3_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P06LogP3 := by
  have hBridge1 : q11EdgeS004G000082P06LogP3 = N3.frac (2622660133382762897393873830614258439820206730479884624155377849) (1437704385007243243391318177249078845167194537176255238559957057932099769) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP2 = N3.frac (1901784673565144528590220226707750708595601) (1273834669931846794030325654432610466799997176721) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1273834669931846794030325654432610466799997176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1437704385007243243391318177249078845167194537176255238559957057932099769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1901784673565144528590220226707750708595601 : Int) * (1379052092404469153449 : Int) * (1437704385007243243391318177249078845167194537176255238559957057932099769 : Int) = (2622660133382762897393873830614258439820206730479884624155377849 : Int) * 1273834669931846794030325654432610466799997176721 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP2 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (2622660133382762897393873830614258439820206730479884624155377849) (1437704385007243243391318177249078845167194537176255238559957057932099769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437704385007243243391318177249078845167194537176255238559957057932099769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1437704385007243243391318177249078845167194537176255238559957057932099769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2622660133382762897393873830614258439820206730479884624155377849 : Int) * 1437704385007243243391318177249078845167194537176255238559957057932099769 = (2622660133382762897393873830614258439820206730479884624155377849 : Int) * 1437704385007243243391318177249078845167194537176255238559957057932099769 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP2 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 2 q11EdgeS004G000082P06LogP2 q11EdgeS004G000082P06LogP3 q11EdgeS004G000082P06LogP2_exact hBridge19
theorem q11EdgeS004G000082P06LogP4_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P06LogP4 := by
  have hBridge1 : q11EdgeS004G000082P06LogP4 = N3.frac (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201) (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP3 = N3.frac (2622660133382762897393873830614258439820206730479884624155377849) (1437704385007243243391318177249078845167194537176255238559957057932099769) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1437704385007243243391318177249078845167194537176255238559957057932099769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2622660133382762897393873830614258439820206730479884624155377849 : Int) * (1379052092404469153449 : Int) * (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 : Int) = (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201 : Int) * 1437704385007243243391318177249078845167194537176255238559957057932099769 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP3 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201) (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201 : Int) * 1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 = (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201 : Int) * 1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP3 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 3 q11EdgeS004G000082P06LogP3 q11EdgeS004G000082P06LogP4 q11EdgeS004G000082P06LogP3_exact hBridge19
theorem q11EdgeS004G000082P06LogP5_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P06LogP5 := by
  have hBridge1 : q11EdgeS004G000082P06LogP5 = N3.frac (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249) (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP4 = N3.frac (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201) (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3616784944607283334324770587890233343049976126363747582901478595169227323225756551201 : Int) * (1379052092404469153449 : Int) * (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 : Int) = (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249 : Int) * 1622654766320377066733000559497341637283099336012266804224092784097347260547907806733570904311841 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP4 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249) (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249 : Int) * 1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 = (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249 : Int) * 1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP4 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 4 q11EdgeS004G000082P06LogP4 q11EdgeS004G000082P06LogP5 q11EdgeS004G000082P06LogP4_exact hBridge19
theorem q11EdgeS004G000082P06LogP6_exact : (q11EdgeS004G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P06LogP6 := by
  have hBridge1 : q11EdgeS004G000082P06LogP6 = N3.frac (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801) (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361) := rfl
  have hBridge2 : q11EdgeS004G000082P06LogP5 = N3.frac (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249) (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449) := rfl
  have hBridge3 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hInt4 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge8 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge10 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge9.trans hBridge8
  have hInt11 : (1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4987734845637656145389706534644122161816319968810479508690232722060625028676530916537006210668834294242249 : Int) * (1379052092404469153449 : Int) * (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 : Int) = (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801 : Int) * 1831397690735270481480206837278103623403242627756027919652158286688441355483204444262040057267420583454259607719296277449 * 1128642844274417394859689 := rfl
  have hBridge15 : (q11EdgeS004G000082P06LogP5 * (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801) (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801 : Int) * 2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 = (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801 : Int) * 2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 := rfl
  have hBridge19 : (q11EdgeS004G000082P06LogP5 * (q11EdgeS004G000082P06LogY ^ 2)) = q11EdgeS004G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06LogY ^ 2) 5 q11EdgeS004G000082P06LogP5 q11EdgeS004G000082P06LogP6 q11EdgeS004G000082P06LogP5_exact hBridge19
def q11EdgeS004G000082P06LogPositive : QI := ⟨((171306176907 : Rat) / 274877906944), ((685224707631 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P06LogPositive_exact : logPos q11EdgeS004G000082P06LogArgument q11EdgeS004G000082P06LogK = q11EdgeS004G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082P06LogArgument q11EdgeS004G000082P06LogK q11EdgeS004G000082P06LogDown q11EdgeS004G000082P06LogUp q11EdgeS004G000082P06LogY q11EdgeS004G000082P06LogH0 q11EdgeS004G000082P06LogP6 q11EdgeS004G000082P06LogPositive
    q11EdgeS004G000082P06LogDown_exact q11EdgeS004G000082P06LogUp_exact q11EdgeS004G000082P06LogY_exact q11EdgeS004G000082P06LogH0_exact q11EdgeS004G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06LogDown = N3.frac (512620223245) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082P06LogUp = N3.frac (1025240446491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P06LogY = N3.frac (-37135590643) (1062376037133) := rfl
  have hBridge7 : q11EdgeS004G000082P06LogH0 = N3.frac (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476) (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955) := rfl
  have hBridge8 : q11EdgeS004G000082P06LogP6 = N3.frac (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801) (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (512620223245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512620223244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1062376037133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1062376037132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-37135590643 : Int) * 1 < (0 : Int) * 1062376037133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37135590642 rfl
  have hBridge16 : q11EdgeS004G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082P06LogY) = N3.frac (37135590643) (1062376037133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37135590643) (1062376037133))
  have hInt18 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-37135590643 : Int) * (235125165472299795368582223674625455767687506110120997557766545476605984261950093663035824252249314913297632384928873341476 : Int) * (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) = (-8731511894846962956580336761667554151736146533651014644504021178179483164555879159166006750075622130597415913467818443080248289409068 : Int) * 1062376037133 * 235029370311026378456626544117356631670082803895356916355360313458349973953677903680295140682652308209963316323976355605955 := rfl
  have hBridge22 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0) = N3.frac (-8731511894846962956580336761667554151736146533651014644504021178179483164555879159166006750075622130597415913467818443080248289409068) (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8731511894846962956580336761667554151736146533651014644504021178179483164555879159166006750075622130597415913467818443080248289409068 : Int) * (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) = (-17463023789693925913160673523335108303472293067302029289008042356358966329111758318332013500151244261194831826935636886160496578818136 : Int) * 1 * 249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) = N3.frac (-17463023789693925913160673523335108303472293067302029289008042356358966329111758318332013500151244261194831826935636886160496578818136) (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2195924786846120956376089132181504466071757855548603136072700090141256580391048622828030129012305643369853726905265634705587772104368207137410815764500854013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37135590643 : Int) * (6878346175235291671919472423589374209022410054003053247999686345724259364490589863957653618905647629386195797314729827959866801 : Int) * (2195924786846120956376089132181504466071757855548603136072700090141256580391048622828030129012305643369853726905265634705587772104368207137410815764500854013 : Int) = (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 1062376037133 * 2066993898669055510570693293297241660264617503541647568338046920341348343106170130223776406293832266976080179976279877977652980828049645369853361 := rfl
  have hBridge32 : ((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) = N3.frac (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043) (2195924786846120956376089132181504466071757855548603136072700090141256580391048622828030129012305643369853726905265634705587772104368207137410815764500854013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1062376037133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-37135590643 : Int) * (-37135590643 : Int) * (1128642844274417394859689 : Int) = (1379052092404469153449 : Int) * 1062376037133 * 1062376037133 := rfl
  have hBridge37 : (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) = N3.frac (1379052092404469153449) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082P06LogY ^ 2) = (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogY) := pow_two q11EdgeS004G000082P06LogY
  have hBridge39 : (q11EdgeS004G000082P06LogY ^ 2) = N3.frac (1379052092404469153449) (1128642844274417394859689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1128642844274417394859689 - (1379052092404469153449 : Int) * 1) * (1128642844274417394859689 : Int) = (1127263792182012925706240 : Int) * 1 * 1128642844274417394859689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2)) = N3.frac (1127263792182012925706240) (1128642844274417394859689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2195924786846120956376089132181504466071757855548603136072700090141256580391048622828030129012305643369853726905265634705587772104368207137410815764500854013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1128642844274417394859689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2193241657557324718124260355303048179739132541297606184420028372405433860077256960566632480763040731656390673294579520504944626981431540434647083917592494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1127263792182012925706240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 1128642844274417394859689 * (2193241657557324718124260355303048179739132541297606184420028372405433860077256960566632480763040731656390673294579520504944626981431540434647083917592494080 : Int) = (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 2195924786846120956376089132181504466071757855548603136072700090141256580391048622828030129012305643369853726905265634705587772104368207137410815764500854013 * (1127263792182012925706240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))) = N3.frac (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043) (2193241657557324718124260355303048179739132541297606184420028372405433860077256960566632480763040731656390673294579520504944626981431540434647083917592494080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2193241657557324718124260355303048179739132541297606184420028372405433860077256960566632480763040731656390673294579520504944626981431540434647083917592494080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * (1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 : Int) = (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 1 * 2193241657557324718124260355303048179739132541297606184420028372405433860077256960566632480763040731656390673294579520504944626981431540434647083917592494080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2)))) = N3.frac (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043) (1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1025240446491 : Int) * 549755813888 - (512620223245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1025240446490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (512620223245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1025240446490 : Int) = (1 : Int) * 1099511627776 * (512620223245 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) / q11EdgeS004G000082P06LogDown) = N3.frac (1) (1025240446490) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17463023789693925913160673523335108303472293067302029289008042356358966329111758318332013500151244261194831826935636886160496578818136 : Int) * 1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 - (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015) * (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) = (-5905630326040524468431149217340408179433082141669290501462478410454927884586889621696452166842383388572371830467040670125536359243128144038040984384825724903 : Int) * 249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 * 1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) = N3.frac (-5905630326040524468431149217340408179433082141669290501462478410454927884586889621696452166842383388572371830467040670125536359243128144038040984384825724903) (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5905630326040524468431149217340408179433082141669290501462478410454927884586889621696452166842383388572371830467040670125536359243128144038040984384825724903 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) * (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Int) = (5018575822451112966520549836593978178292711460762790064048771319114035919324263155837492953619408098660706543527476016669141359104409408583130346709447687891468414216297161 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogK : Rat) * L2.lo)) = N3.frac (5018575822451112966520549836593978178292711460762790064048771319114035919324263155837492953619408098660706543527476016669141359104409408583130346709447687891468414216297161) (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17463023789693925913160673523335108303472293067302029289008042356358966329111758318332013500151244261194831826935636886160496578818136 : Int) * 1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 + (255431447864382535735108585982942097350798136978744908889847910727212669114081875413536484678467656005689144484126805525259429354741943043 : Int) * 249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015) * (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) = (-5905630326040524429094706246225497676226359900296207509439565315728211915550311369705701123273774574887753189983021645249408108687600093148088863754566496281 : Int) * 249689571040892567598579592663134331636939692676318456416230643394222531577922099422178827738272887555796148903568529821446061795927015 * 1096620828778662359062130177651524089869566270648803092210014186202716930038628480283316240381520365828195336647289760252472313490715770217323541958796247040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) = N3.frac (-5905630326040524429094706246225497676226359900296207509439565315728211915550311369705701123273774574887753189983021645249408108687600093148088863754566496281) (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1025240446490 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5905630326040524429094706246225497676226359900296207509439565315728211915550311369705701123273774574887753189983021645249408108687600093148088863754566496281 : Int) * 1025240446490 + (1 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) * (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) = (-5905630325958163453086547352927421367243998543554923096595860088157863475718921350494936116477953629310831613055613273938029695123856485736261544297703665689 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 * 1025240446490 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) / q11EdgeS004G000082P06LogDown)) = N3.frac (-5905630325958163453086547352927421367243998543554923096595860088157863475718921350494936116477953629310831613055613273938029695123856485736261544297703665689) (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5905630325958163453086547352927421367243998543554923096595860088157863475718921350494936116477953629310831613055613273938029695123856485736261544297703665689 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080) * (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Int) = (5018575822458967525029331428794156688370842909679562406710302283501645615423367022752158676845707780538162785890528810587395992534996506689630954030796562319333815744734519 : Int) * 84439803815957001647784023679167354919956602839957838100171092337609203612974392981815350509377068168771040921841311539440368138785114306733912730827311022080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) / q11EdgeS004G000082P06LogDown)) + ((q11EdgeS004G000082P06LogK : Rat) * L2.hi)) = N3.frac (5018575822458967525029331428794156688370842909679562406710302283501645615423367022752158676845707780538162785890528810587395992534996506689630954030796562319333815744734519) (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (685224707628 : Int) * 8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 ≤ (5018575822451112966520549836593978178292711460762790064048771319114035919324263155837492953619408098660706543527476016669141359104409408583130346709447687891468414216297161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8011028293335523715572837737870974103709499244821538824363393511777752185571620824303945720226331590943241617839655772668997640059986079748009759326217337850310838437543936 rfl
  have hInt115 : (5018575822451112966520549836593978178292711460762790064048771319114035919324263155837492953619408098660706543527476016669141359104409408583130346709447687891468414216297161 : Int) * 1099511627776 < ((685224707628 : Int)+1) * 8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41778924830541657636545623866024923538559345109743037911834257845928273734561367717934478192959730694011277691169989072675651984187571635763351142390662149689161562456063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogK : Rat) * L2.lo))) = N3.frac (685224707628) 1099511627776 := root129_rdn_cert (685224707628 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((685224707631 : Int)-1) * 8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 < (5018575822458967525029331428794156688370842909679562406710302283501645615423367022752158676845707780538162785890528810587395992534996506689630954030796562319333815744734519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541592268455672599637369868177706388191132492755733969860761936216761393199436671721238957660629746481282028462829333304658402394328940009347576556709665414308686666399743 rfl
  have hInt119 : (5018575822458967525029331428794156688370842909679562406710302283501645615423367022752158676845707780538162785890528810587395992534996506689630954030796562319333815744734519 : Int) * 1099511627776 ≤ (685224707631 : Int) * 8052807218166065373209383361736999027248058589931281862275227769623680459306182192021880198419291321637252895530825761741673292044173651383773110468608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7511214949710392773572013493559292639056926097175547892414465833406919066106745520300641240758661575155970867067996428437014889649844711374425533911898334585691313333600256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) / q11EdgeS004G000082P06LogDown)) + ((q11EdgeS004G000082P06LogK : Rat) * L2.hi))) = N3.frac (685224707631) 1099511627776 := root129_rup_cert (685224707631 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082P06LogPositive.lo = N3.frac (171306176907) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G000082P06LogPositive.hi = N3.frac (685224707631) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (685224707628 : Int) * 274877906944 = (171306176907 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogK : Rat) * L2.lo))) = q11EdgeS004G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (685224707631 : Int) * 1099511627776 = (685224707631 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082P06LogY * q11EdgeS004G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082P06LogY) * q11EdgeS004G000082P06LogP6) / ((1 : Rat) - (q11EdgeS004G000082P06LogY ^ 2))))) + ((q11EdgeS004G000082P06LogUp - q11EdgeS004G000082P06LogDown) / q11EdgeS004G000082P06LogDown)) + ((q11EdgeS004G000082P06LogK : Rat) * L2.hi))) = q11EdgeS004G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082P06LogValue : QI := ⟨((171306176907 : Rat) / 274877906944), ((685224707631 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082P06LogValue_exact : logI q11EdgeS004G000082P06LogArgument = q11EdgeS004G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082P06LogArgument q11EdgeS004G000082P06LogK q11EdgeS004G000082P06LogPositive q11EdgeS004G000082P06LogValue q11EdgeS004G000082P06LogK_exact q11EdgeS004G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06LogArgument = N3.frac (84511667511966916757989316164539635542561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (84511667511966916757989316164539635542561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84511667511966916757989316164539635542560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P06LogPositive.lo = N3.frac (171306176907) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G000082P06LogPositive.hi = N3.frac (685224707631) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082P06LogValue.lo = N3.frac (171306176907) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G000082P06LogValue.hi = N3.frac (685224707631) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (171306176907 : Int) * 274877906944 = (171306176907 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G000082P06LogPositive.lo = q11EdgeS004G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (685224707631 : Int) * 1099511627776 = (685224707631 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082P06LogPositive.hi = q11EdgeS004G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082P06AtanMagnitude : Rat := ((266467947650943528081 : Rat) / 116217470230000000000)
def q11EdgeS004G000082P06AtanReduced : Rat := ((116217470230000000000 : Rat) / 266467947650943528081)
def q11EdgeS004G000082P06AtanRatio : Rat := ((-34033007190943528081 : Rat) / 649153365531887056162)
def q11EdgeS004G000082P06AtanDown : Rat := ((-7205478921 : Rat) / 137438953472)
def q11EdgeS004G000082P06AtanUp : Rat := ((-57643831367 : Rat) / 1099511627776)
def q11EdgeS004G000082P06AtanIndex : Nat := 2
theorem q11EdgeS004G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082P06AtanArgument = q11EdgeS004G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082P06AtanArgument = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (266467947650943528081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266467947650943528081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082P06AtanMagnitude = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266467947650943528081 : Int) * 116217470230000000000 = (266467947650943528081 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082P06AtanArgument = q11EdgeS004G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082P06AtanMagnitude = q11EdgeS004G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G000082P06AtanMagnitude = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (266467947650943528081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150250477420943528080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (266467947650943528081 : Int) = (116217470230000000000 : Int) * 1 * (266467947650943528081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082P06AtanMagnitude) = N3.frac (116217470230000000000) (266467947650943528081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082P06AtanReduced = N3.frac (116217470230000000000) (266467947650943528081) := rfl
  have hInt14 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 266467947650943528081 = (116217470230000000000 : Int) * 266467947650943528081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082P06AtanMagnitude) = q11EdgeS004G000082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082P06AtanIndex_exact : atIdx q11EdgeS004G000082P06AtanReduced = q11EdgeS004G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G000082P06AtanReduced = N3.frac (116217470230000000000) (266467947650943528081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (266467947650943528081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266467947650943528080 rfl
  have hInt12 : (1 : Int) * 266467947650943528081 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663271814189056471919 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (266467947650943528081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266467947650943528080 rfl
  have hInt24 : (3 : Int) * 266467947650943528081 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130335918887169415757 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (266467947650943528081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266467947650943528080 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (116217470230000000000 : Int) * 8 < (5 : Int) * 266467947650943528081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402599976414717640404 rfl
  have hBridge37 : q11EdgeS004G000082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G000082P06AtanIndex]
theorem q11EdgeS004G000082P06AtanRatio_exact : (q11EdgeS004G000082P06AtanReduced - (q11EdgeS004G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082P06AtanReduced * ((q11EdgeS004G000082P06AtanIndex : Rat) / 4)) = q11EdgeS004G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G000082P06AtanReduced = N3.frac (116217470230000000000) (266467947650943528081) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G000082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G000082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G000082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532935895301887056162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 2 - (1 : Int) * 266467947650943528081) * (532935895301887056162 : Int) = (-34033007190943528081 : Int) * 266467947650943528081 * 2 := rfl
  have hBridge16 : (q11EdgeS004G000082P06AtanReduced - ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-34033007190943528081) (532935895301887056162) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (266467947650943528081 : Int) = (58108735115000000000 : Int) * 266467947650943528081 * 2 := rfl
  have hBridge22 : (q11EdgeS004G000082P06AtanReduced * ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (58108735115000000000) (266467947650943528081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 266467947650943528081 + (58108735115000000000 : Int) * 1) * (266467947650943528081 : Int) = (324576682765943528081 : Int) * 1 * 266467947650943528081 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082P06AtanReduced * ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (324576682765943528081) (266467947650943528081) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (532935895301887056162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (266467947650943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649153365531887056162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (324576682765943528081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-34033007190943528081 : Int) * 266467947650943528081 * (649153365531887056162 : Int) = (-34033007190943528081 : Int) * 532935895301887056162 * (324576682765943528081 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082P06AtanReduced - ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P06AtanReduced * ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-34033007190943528081) (649153365531887056162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082P06AtanRatio = N3.frac (-34033007190943528081) (649153365531887056162) := rfl
  have hInt35 : (649153365531887056162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (649153365531887056162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-34033007190943528081 : Int) * 649153365531887056162 = (-34033007190943528081 : Int) * 649153365531887056162 := rfl
  have hBridge38 : ((q11EdgeS004G000082P06AtanReduced - ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082P06AtanReduced * ((q11EdgeS004G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082P06AtanDown_exact : rdn q11EdgeS004G000082P06AtanRatio = q11EdgeS004G000082P06AtanDown := by
  have hBridge1 : q11EdgeS004G000082P06AtanRatio = N3.frac (-34033007190943528081) (649153365531887056162) := rfl
  have hInt2 : 0 < (649153365531887056162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57643831368 : Int) * 649153365531887056162 ≤ (-34033007190943528081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63129286591597711760 rfl
  have hInt4 : (-34033007190943528081 : Int) * 1099511627776 < ((-57643831368 : Int)+1) * 649153365531887056162 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586024078940289344401 rfl
  have hBridge5 : (rdn q11EdgeS004G000082P06AtanRatio) = N3.frac (-57643831368) 1099511627776 := root129_rdn_cert (-57643831368 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57643831368 : Int) * 137438953472 = (-7205478921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082P06AtanRatio) = q11EdgeS004G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082P06AtanUp_exact : rup q11EdgeS004G000082P06AtanRatio = q11EdgeS004G000082P06AtanUp := by
  have hBridge1 : q11EdgeS004G000082P06AtanRatio = N3.frac (-34033007190943528081) (649153365531887056162) := rfl
  have hInt2 : 0 < (649153365531887056162 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57643831367 : Int)-1) * 649153365531887056162 < (-34033007190943528081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63129286591597711759 rfl
  have hInt4 : (-34033007190943528081 : Int) * 1099511627776 ≤ (-57643831367 : Int) * 649153365531887056162 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586024078940289344402 rfl
  have hBridge5 : (rup q11EdgeS004G000082P06AtanRatio) = N3.frac (-57643831367) 1099511627776 := root129_rup_cert (-57643831367 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082P06AtanUp = N3.frac (-57643831367) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57643831367 : Int) * 1099511627776 = (-57643831367 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082P06AtanRatio) = q11EdgeS004G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082P06AtanH0 : Rat := ((925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G000082P06AtanH1 : Rat := ((48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G000082P06AtanH2 : Rat := ((517962255541608440790920734763164993486044556061068920033654343805453 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G000082P06AtanH3 : Rat := ((3916559412737209121649423753138210021864418151 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G000082P06AtanH4 : Rat := ((207316854907935611484455 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082P06AtanP1 : Rat := ((51918926480975324241 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G000082P06AtanP2 : Rat := ((2695574926936920765526232860735082226081 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G000082P06AtanP3 : Rat := ((139951356455598420392615185108378824883139880299105041729521 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G000082P06AtanP4 : Rat := ((7266124186730985723280297510143737368517438116924855388801888322420198396618561 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G000082P06AtanP5 : Rat := ((377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G000082P06AtanP6 : Rat := ((19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G000082P06AtanH6_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 6 0 = q11EdgeS004G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082P06AtanH5_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 5 1 = q11EdgeS004G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-51918926480975324241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH6)) = q11EdgeS004G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 5 0 q11EdgeS004G000082P06AtanH6 q11EdgeS004G000082P06AtanH5 q11EdgeS004G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0f4eb794ef2004cb : q11EdgeS004G000082P06AtanH4 = N3.frac (207316854907935611484455) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanH4_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 4 2 = q11EdgeS004G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH4 = N3.frac (207316854907935611484455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f4eb794ef2004cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51918926480975324241 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-51918926480975324241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH5) = N3.frac (-51918926480975324241) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-51918926480975324241 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207316854907935611484455 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH5)) = N3.frac (207316854907935611484455) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207316854907935611484455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207316854907935611484455 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH5)) = q11EdgeS004G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 4 1 q11EdgeS004G000082P06AtanH5 q11EdgeS004G000082P06AtanH4 q11EdgeS004G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e4bd5c28f8a93033 : q11EdgeS004G000082P06AtanH3 = N3.frac (3916559412737209121649423753138210021864418151) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanH3_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 3 3 = q11EdgeS004G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH3 = N3.frac (3916559412737209121649423753138210021864418151) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4bd5c28f8a93033
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH4 = N3.frac (207316854907935611484455) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_0f4eb794ef2004cb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-51918926480975324241 : Int) * (207316854907935611484455 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1195963172025793037266094692557371884019295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH4) = N3.frac (-1195963172025793037266094692557371884019295) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1195963172025793037266094692557371884019295 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3916559412737209121649423753138210021864418151 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH4)) = N3.frac (3916559412737209121649423753138210021864418151) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3916559412737209121649423753138210021864418151 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3916559412737209121649423753138210021864418151 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH4)) = q11EdgeS004G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 3 2 q11EdgeS004G000082P06AtanH4 q11EdgeS004G000082P06AtanH3 q11EdgeS004G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_17c2d674494bd590 : q11EdgeS004G000082P06AtanH2 = N3.frac (517962255541608440790920734763164993486044556061068920033654343805453) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanH2_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 2 4 = q11EdgeS004G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH2 = N3.frac (517962255541608440790920734763164993486044556061068920033654343805453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_17c2d674494bd590
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH3 = N3.frac (3916559412737209121649423753138210021864418151) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4bd5c28f8a93033
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-51918926480975324241 : Int) * (3916559412737209121649423753138210021864418151 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-203343560208275051283861132392579396294094814567420045518030698391 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH3) = N3.frac (-203343560208275051283861132392579396294094814567420045518030698391) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-203343560208275051283861132392579396294094814567420045518030698391 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517962255541608440790920734763164993486044556061068920033654343805453 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH3)) = N3.frac (517962255541608440790920734763164993486044556061068920033654343805453) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517962255541608440790920734763164993486044556061068920033654343805453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517962255541608440790920734763164993486044556061068920033654343805453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH3)) = q11EdgeS004G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 2 3 q11EdgeS004G000082P06AtanH3 q11EdgeS004G000082P06AtanH2 q11EdgeS004G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2bf642645f6b1aeb : q11EdgeS004G000082P06AtanH1 = N3.frac (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanH1_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 1 5 = q11EdgeS004G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH1 = N3.frac (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bf642645f6b1aeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH2 = N3.frac (517962255541608440790920734763164993486044556061068920033654343805453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_17c2d674494bd590
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-51918926480975324241 : Int) * (517962255541608440790920734763164993486044556061068920033654343805453 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-26892044265384922362124013976109941714235672424168422000172742995848471347423846498886173 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH2) = N3.frac (-26892044265384922362124013976109941714235672424168422000172742995848471347423846498886173) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-26892044265384922362124013976109941714235672424168422000172742995848471347423846498886173 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH2)) = N3.frac (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH2)) = q11EdgeS004G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 1 4 q11EdgeS004G000082P06AtanH2 q11EdgeS004G000082P06AtanH1 q11EdgeS004G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1895b3a6fd922f9 : q11EdgeS004G000082P06AtanH0 = N3.frac (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanH0_exact : hsum (-q11EdgeS004G000082P06AtanDown ^ 2) 0 6 = q11EdgeS004G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge8 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (-51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082P06AtanH0 = N3.frac (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a1895b3a6fd922f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082P06AtanH1 = N3.frac (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2bf642645f6b1aeb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-51918926480975324241 : Int) * (48935502047752416683748102335422332175158251205314085764931611333602254611513017953041340841 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-846892911042291717479507069183433572965888613412419834849869728974173679659412652480578717207056596359123542227 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH1) = N3.frac (-846892911042291717479507069183433572965888613412419834849869728974173679659412652480578717207056596359123542227) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-846892911042291717479507069183433572965888613412419834849869728974173679659412652480578717207056596359123542227 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH1)) = N3.frac (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082P06AtanDown ^ 2)) * q11EdgeS004G000082P06AtanH1)) = q11EdgeS004G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082P06AtanDown ^ 2) 0 5 q11EdgeS004G000082P06AtanH1 q11EdgeS004G000082P06AtanH0 q11EdgeS004G000082P06AtanH1_exact hBridge33
theorem q11EdgeS004G000082P06AtanP0_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aec729b7a72f3f0e : q11EdgeS004G000082P06AtanP1 = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP1_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP1 = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aec729b7a72f3f0e
  have hBridge2 : q11EdgeS004G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP0 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51918926480975324241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (51918926480975324241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP0 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 0 q11EdgeS004G000082P06AtanP0 q11EdgeS004G000082P06AtanP1 q11EdgeS004G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d81398ad0237426f : q11EdgeS004G000082P06AtanP2 = N3.frac (2695574926936920765526232860735082226081) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP2_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP2 = N3.frac (2695574926936920765526232860735082226081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d81398ad0237426f
  have hBridge2 : q11EdgeS004G000082P06AtanP1 = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_aec729b7a72f3f0e
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51918926480975324241 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2695574926936920765526232860735082226081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP1 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (2695574926936920765526232860735082226081) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2695574926936920765526232860735082226081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2695574926936920765526232860735082226081 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP1 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 1 q11EdgeS004G000082P06AtanP1 q11EdgeS004G000082P06AtanP2 q11EdgeS004G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a750731e4b22ee94 : q11EdgeS004G000082P06AtanP3 = N3.frac (139951356455598420392615185108378824883139880299105041729521) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP3_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP3 = N3.frac (139951356455598420392615185108378824883139880299105041729521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a750731e4b22ee94
  have hBridge2 : q11EdgeS004G000082P06AtanP2 = N3.frac (2695574926936920765526232860735082226081) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d81398ad0237426f
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2695574926936920765526232860735082226081 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (139951356455598420392615185108378824883139880299105041729521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP2 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (139951356455598420392615185108378824883139880299105041729521) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139951356455598420392615185108378824883139880299105041729521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (139951356455598420392615185108378824883139880299105041729521 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP2 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 2 q11EdgeS004G000082P06AtanP2 q11EdgeS004G000082P06AtanP3 q11EdgeS004G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9c4ebf1681ebd022 : q11EdgeS004G000082P06AtanP4 = N3.frac (7266124186730985723280297510143737368517438116924855388801888322420198396618561) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP4_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP4 = N3.frac (7266124186730985723280297510143737368517438116924855388801888322420198396618561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9c4ebf1681ebd022
  have hBridge2 : q11EdgeS004G000082P06AtanP3 = N3.frac (139951356455598420392615185108378824883139880299105041729521) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a750731e4b22ee94
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139951356455598420392615185108378824883139880299105041729521 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (7266124186730985723280297510143737368517438116924855388801888322420198396618561 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP3 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (7266124186730985723280297510143737368517438116924855388801888322420198396618561) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7266124186730985723280297510143737368517438116924855388801888322420198396618561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (7266124186730985723280297510143737368517438116924855388801888322420198396618561 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP3 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 3 q11EdgeS004G000082P06AtanP3 q11EdgeS004G000082P06AtanP4 q11EdgeS004G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba728a3ff0919e75 : q11EdgeS004G000082P06AtanP5 = N3.frac (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP5_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP5 = N3.frac (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ba728a3ff0919e75
  have hBridge2 : q11EdgeS004G000082P06AtanP4 = N3.frac (7266124186730985723280297510143737368517438116924855388801888322420198396618561) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9c4ebf1681ebd022
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7266124186730985723280297510143737368517438116924855388801888322420198396618561 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP4 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP4 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 4 q11EdgeS004G000082P06AtanP4 q11EdgeS004G000082P06AtanP5 q11EdgeS004G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3974204c76899dfa : q11EdgeS004G000082P06AtanP6 = N3.frac (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanP6_exact : (q11EdgeS004G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G000082P06AtanP6 = N3.frac (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3974204c76899dfa
  have hBridge2 : q11EdgeS004G000082P06AtanP5 = N3.frac (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ba728a3ff0919e75
  have hBridge3 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7205478921 : Int) * (-7205478921 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (51918926480975324241 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082P06AtanDown ^ 2) = (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanDown) := pow_two q11EdgeS004G000082P06AtanDown
  have hBridge10 : (q11EdgeS004G000082P06AtanDown ^ 2) = N3.frac (51918926480975324241) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377249367452522666362354531783419946867820666640423818242491258933022777848484192446646694973837201 : Int) * (51918926480975324241 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082P06AtanP5 * (q11EdgeS004G000082P06AtanDown ^ 2)) = N3.frac (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082P06AtanP5 * (q11EdgeS004G000082P06AtanDown ^ 2)) = q11EdgeS004G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082P06AtanDown ^ 2) 5 q11EdgeS004G000082P06AtanP5 q11EdgeS004G000082P06AtanP6 q11EdgeS004G000082P06AtanP5_exact hBridge19
def q11EdgeS004G000082P06AtanSeries : QI := ⟨((-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801 : Rat) / (5005 * 2 ^ 481)), ((-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G000082P06AtanShifted : QI := ⟨((1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239 : Rat) / (477313995361328125 * 2 ^ 481)), ((245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G000082P06AtanPositive : QI := ⟨((691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Rat) / (95462799072265625 * 2 ^ 481)), ((3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G000082P06AtanValue : QI := ⟨((79682124661 : Rat) / 68719476736), ((637456997289 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7adbc6735ee01688 : q11EdgeS004G000082P06AtanSeries.lo = N3.frac (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbe17664c00e5d56 : q11EdgeS004G000082P06AtanSeries.hi = N3.frac (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanSeries_exact : atser q11EdgeS004G000082P06AtanRatio = q11EdgeS004G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082P06AtanRatio q11EdgeS004G000082P06AtanDown q11EdgeS004G000082P06AtanUp q11EdgeS004G000082P06AtanH0 q11EdgeS004G000082P06AtanP6 q11EdgeS004G000082P06AtanSeries
    q11EdgeS004G000082P06AtanDown_exact q11EdgeS004G000082P06AtanUp_exact q11EdgeS004G000082P06AtanH0_exact q11EdgeS004G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06AtanDown = N3.frac (-7205478921) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G000082P06AtanUp = N3.frac (-57643831367) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082P06AtanH0 = N3.frac (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a1895b3a6fd922f9
  have hBridge7 : q11EdgeS004G000082P06AtanP6 = N3.frac (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_3974204c76899dfa
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7205478921 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7205478920 rfl
  have hBridge11 : q11EdgeS004G000082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-7205478921 : Int) * (925042534921713720045669323409044796099623199468203605992792522887883912381523820098648114406004156886950921396013 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-6665374486406814594985565467160204139040577979810719492717255801595057576960080795580205128948859388287301844080499564941973 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) = N3.frac (-6665374486406814594985565467160204139040577979810719492717255801595057576960080795580205128948859388287301844080499564941973) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082P06AtanDown) = N3.frac (7205478921) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7205478921) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7205478921 : Int) * (19586382173761969658379015748463363169080461905191870334387971865031932588348808277720405536880162782978498762922889441 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) = N3.frac (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat)) = N3.frac (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-6665374486406814594985565467160204139040577979810719492717255801595057576960080795580205128948859388287301844080499564941973 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) - (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat))) = N3.frac (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-6665374486406814594985565467160204139040577979810719492717255801595057576960080795580205128948859388287301844080499564941973 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (141129263891692031644891569004279801455577027210803522154997752709428647257240308240584696027561701035800270432465456215538973161 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-1636769735659864823391088130100774279819500931555750201262597089262747909456090239382072655367131769125555660399570701977578100821127280267588167831 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) + (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat))) = N3.frac (-1636769735659864823391088130100774279819500931555750201262597089262747909456090239382072655367131769125555660399570701977578100821127280267588167831) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-57643831367 : Int) * 137438953472 - (-7205478921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G000082P06AtanUp - q11EdgeS004G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1636769735659864823391088130100774279819500931555750201262597089262747909456090239382072655367131769125555660399570701977578100821127280267588167831 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) + (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P06AtanUp - q11EdgeS004G000082P06AtanDown)) = N3.frac (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082P06AtanSeries.lo = N3.frac (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7adbc6735ee01688
  have hBridge53 : q11EdgeS004G000082P06AtanSeries.hi = N3.frac (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bbe17664c00e5d56
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) - (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat))) = q11EdgeS004G000082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082P06AtanDown * q11EdgeS004G000082P06AtanH0) + (((-q11EdgeS004G000082P06AtanDown) * q11EdgeS004G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G000082P06AtanUp - q11EdgeS004G000082P06AtanDown)) = q11EdgeS004G000082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_83884700d99aa6e1 : q11EdgeS004G000082P06AtanShifted.lo = N3.frac (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e93f0e1fc77dc531 : q11EdgeS004G000082P06AtanShifted.hi = N3.frac (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanShifted_exact : atanS q11EdgeS004G000082P06AtanReduced = q11EdgeS004G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082P06AtanReduced q11EdgeS004G000082P06AtanRatio q11EdgeS004G000082P06AtanIndex q11EdgeS004G000082P06AtanSeries q11EdgeS004G000082P06AtanShifted
    q11EdgeS004G000082P06AtanIndex_exact q11EdgeS004G000082P06AtanRatio_exact q11EdgeS004G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082P06AtanSeries.lo = N3.frac (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7adbc6735ee01688
  have hBridge9 : q11EdgeS004G000082P06AtanSeries.hi = N3.frac (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bbe17664c00e5d56
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-1636769735659864932060621326703638646386009064851197322056908041581459968804359825642131043442169114375771601622080499543786333819528566232597501801 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G000082P06AtanSeries.lo) = N3.frac (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-1636769735631444293585623188794529235612630129255437896495096879171272452839691023467951119380822501869130764730573698691333083473023056196094290071 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G000082P06AtanSeries.hi) = N3.frac (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082P06AtanShifted.lo = N3.frac (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83884700d99aa6e1
  have hBridge21 : q11EdgeS004G000082P06AtanShifted.hi = N3.frac (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e93f0e1fc77dc531
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G000082P06AtanSeries.lo) = q11EdgeS004G000082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G000082P06AtanSeries.hi) = q11EdgeS004G000082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_906c1a271c7ceaf0 : q11EdgeS004G000082P06AtanPositive.lo = N3.frac (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11f2a6d78bddf8a2 : q11EdgeS004G000082P06AtanPositive.hi = N3.frac (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082P06AtanPositive_exact : atanP q11EdgeS004G000082P06AtanMagnitude = q11EdgeS004G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082P06AtanMagnitude q11EdgeS004G000082P06AtanReduced q11EdgeS004G000082P06AtanShifted q11EdgeS004G000082P06AtanPositive
    q11EdgeS004G000082P06AtanReduced_exact q11EdgeS004G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06AtanMagnitude = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (266467947650943528081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150250477420943528080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082P06AtanShifted.lo = N3.frac (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_83884700d99aa6e1
  have hBridge24 : q11EdgeS004G000082P06AtanShifted.hi = N3.frac (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e93f0e1fc77dc531
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (245125135220309028204788338244172876716146861899293952089588927509831219231113083414200918331023075212306971111905187705449002521044575905306377211498864151596293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P06AtanShifted.hi) = N3.frac (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1225625676098834737724014281009513704849816500595065473082760365754048838581029192387240143950139059002585852246158823937194971604186160172695192678421208676843239 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P06AtanShifted.lo) = N3.frac (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082P06AtanPositive.lo = N3.frac (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_906c1a271c7ceaf0
  have hBridge46 : q11EdgeS004G000082P06AtanPositive.hi = N3.frac (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11f2a6d78bddf8a2
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082P06AtanShifted.hi) = q11EdgeS004G000082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082P06AtanShifted.lo) = q11EdgeS004G000082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082P06AtanValue_exact : atanI q11EdgeS004G000082P06AtanArgument = q11EdgeS004G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082P06AtanArgument q11EdgeS004G000082P06AtanMagnitude q11EdgeS004G000082P06AtanPositive q11EdgeS004G000082P06AtanValue
    q11EdgeS004G000082P06AtanMagnitude_exact q11EdgeS004G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06AtanArgument = N3.frac (266467947650943528081) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (266467947650943528081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266467947650943528081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082P06AtanPositive.lo = N3.frac (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_906c1a271c7ceaf0
  have hBridge10 : q11EdgeS004G000082P06AtanPositive.hi = N3.frac (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11f2a6d78bddf8a2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1274913994576 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 137638093736011115247732195668560509521106209959263490714737367560041016510381230144210005998429918667752995258416106186320838101153529244085480502596420635721728 rfl
  have hInt13 : (691103576321757118442840769441785600666510948829926434471305101017674794878931294446954143995131337352254124303338004663875854981402435847823903814784462775153403 : Int) * 1099511627776 < ((1274913994576 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 458383615489893010655011873816714658335939295718462515222842000379907468016936844223394518455029909352531039099137000029793859098661758077309719497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G000082P06AtanPositive.lo) = N3.frac (1274913994576) 1099511627776 := root129_rdn_cert (1274913994576 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1274913994578 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 688201883166483683367399653326303104592767571411009695962915597753966007559984165344561339930112846181588693418742368254892660191689226727687073191273239880400895 rfl
  have hInt17 : (3455517881611495995529031800150926285211041154788168338918135914525424382117632181117033879793815955679409737941393633609936416766987726248359079882990808139940121 : Int) * 1099511627776 ≤ (1274913994578 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2291906662963036946146320694100072734692459956977620333724981241945776415076606206493461282337186293919831478369023162825680825807387209879288926808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G000082P06AtanPositive.hi) = N3.frac (1274913994578) 1099511627776 := root129_rup_cert (1274913994578 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082P06AtanValue.lo = N3.frac (79682124661) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G000082P06AtanValue.hi = N3.frac (637456997289) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274913994576 : Int) * 68719476736 = (79682124661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082P06AtanPositive.lo) = q11EdgeS004G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1274913994578 : Int) * 549755813888 = (637456997289 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082P06AtanPositive.hi) = q11EdgeS004G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082P06 : EV := ⟨⟨((-125710890043 : Rat) / 549755813888), ((-125710890041 : Rat) / 549755813888)⟩, ⟨((171306176907 : Rat) / 549755813888), ((685224707631 : Rat) / 2199023255552)⟩, ⟨((79682124661 : Rat) / 68719476736), ((637456997289 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G000082P06AtU_exact : edge q11EdgeS004G000082P06U q11EdgeS004G000082Y = q11EdgeS004G000082P06 := by
  refine q11Edge082_exact q11EdgeS004G000082P06U q11EdgeS004G000082Y q11EdgeS004G000082P06LogArgument q11EdgeS004G000082P06AtanArgument q11EdgeS004G000082P06LogValue q11EdgeS004G000082P06AtanValue q11EdgeS004G000082P06
    q11EdgeS004G000082P06LogArgument_exact q11EdgeS004G000082P06AtanArgument_exact q11EdgeS004G000082P06LogValue_exact q11EdgeS004G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082P06U = N3.frac (266467947650943528081) (212877805902500845000) := rfl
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
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (266467947650943528081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266467947650943528081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082P06LogValue.lo = N3.frac (171306176907) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G000082P06LogValue.hi = N3.frac (685224707631) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (171306176907 : Int) * (549755813888 : Int) = (171306176907 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) = N3.frac (171306176907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (685224707631 : Int) * (2199023255552 : Int) = (685224707631 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) = N3.frac (685224707631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082P06AtanValue.lo = N3.frac (79682124661) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G000082P06AtanValue.hi = N3.frac (637456997289) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((171306176907 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-378449636981 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-378449636981) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (266467947650943528081 : Int) * (-378449636981 : Int) * (117030811442621042417582735360000 : Int) = (-100844698055571689904385829563461 : Int) * 212877805902500845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-100844698055571689904385829563461) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (22857580359886922347184128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (79682124661 : Int) * (22857580359886922347184128 : Int) = (14469460860395181784421875 : Int) * 42575561180500169 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.lo) = N3.frac (14469460860395181784421875) (22857580359886922347184128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (22857580359886922347184128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-100844698055571689904385829563461 : Int) * 22857580359886922347184128 + (14469460860395181784421875 : Int) * 117030811442621042417582735360000) * (117030811442621042417582735360000 : Int) = (-26761058450348359168145829563461 : Int) * 117030811442621042417582735360000 * 22857580359886922347184128 := rfl
  have hBridge57 : ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.lo)) = N3.frac (-26761058450348359168145829563461) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((685224707631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1513798547921 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1513798547921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (266467947650943528081 : Int) * (-1513798547921 : Int) * (468123245770484169670330941440000 : Int) = (-403378792221487355774590487669601 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-403378792221487355774590487669601) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (637456997289 : Int) * (182860642879095378777473024 : Int) = (115755686883343044072609375 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.hi) = N3.frac (115755686883343044072609375) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-403378792221487355774590487669601 : Int) * 182860642879095378777473024 + (115755686883343044072609375 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (-107044233800129162948710487669601 : Int) * 468123245770484169670330941440000 * 182860642879095378777473024 := rfl
  have hBridge77 : ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.hi)) = N3.frac (-107044233800129162948710487669601) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117030811442621042417582735360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-251421780086 : Int) * 117030811442621042417582735360000 ≤ (-26761058450348359168145829563461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61595670930849918325388438667264 rfl
  have hInt80 : (-26761058450348359168145829563461 : Int) * 1099511627776 < ((-251421780086 : Int)+1) * 117030811442621042417582735360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55435140511771124092194296692735 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.lo))) = N3.frac (-251421780086) 1099511627776 := root129_rdn_cert (-251421780086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-251421780082 : Int)-1) * 468123245770484169670330941440000 < (-107044233800129162948710487669601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232096606501788270792258957082623 rfl
  have hInt84 : (-107044233800129162948710487669601 : Int) * 1099511627776 ≤ (-251421780082 : Int) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236026639268695898878071984357376 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.hi))) = N3.frac (-251421780082) 1099511627776 := root129_rup_cert (-251421780082 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082P06.g.lo = N3.frac (-125710890043) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-251421780086 : Int) * 549755813888 = (-125710890043 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.lo))) = q11EdgeS004G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082P06.g.hi = N3.frac (-125710890041) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-251421780082 : Int) * 549755813888 = (-125710890041 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082P06AtanValue.hi))) = q11EdgeS004G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082P06.l.lo = N3.frac (171306176907) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (171306176907 : Int) * 549755813888 = (171306176907 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.lo) = q11EdgeS004G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082P06.l.hi = N3.frac (685224707631) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (685224707631 : Int) * 2199023255552 = (685224707631 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082P06LogValue.hi) = q11EdgeS004G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082P06.a.lo = N3.frac (79682124661) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (79682124661 : Int) * 68719476736 = (79682124661 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G000082P06AtanValue.lo = q11EdgeS004G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082P06.a.hi = N3.frac (637456997289) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (637456997289 : Int) * 549755813888 = (637456997289 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G000082P06AtanValue.hi = q11EdgeS004G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082P06_exact : edge (q11EdgeS004G000082X - pinnedEdge 6) q11EdgeS004G000082Y = q11EdgeS004G000082P06 := by
  rw [q11EdgeS004G000082P06U_exact]
  exact q11EdgeS004G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
