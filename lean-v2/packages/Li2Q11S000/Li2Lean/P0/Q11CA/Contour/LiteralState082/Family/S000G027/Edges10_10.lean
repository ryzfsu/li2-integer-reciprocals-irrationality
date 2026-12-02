/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G027.Coordinates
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
def q11EdgeS000G027082F01U : Rat := ((1220937712629130753469 : Rat) / 312639066994466405000)
def q11EdgeS000G027082F01LogArgument : Rat := ((1490916798503079268043265600816471655533961 : Rat) / 97743186211170453044118890673624025000000)
def q11EdgeS000G027082F01AtanArgument : Rat := ((1220937712629130753469 : Rat) / 15096369862500000000)
theorem q11EdgeS000G027082F01U_exact : q11EdgeS000G027082X + frequencyEdge 1 = q11EdgeS000G027082F01U := by
  have hBridge1 : q11EdgeS000G027082X = N3.frac (751979112137431145969) (312639066994466405000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751979112137431145969 : Int) * 2 + (3 : Int) * 312639066994466405000) * (312639066994466405000 : Int) = (1220937712629130753469 : Int) * 312639066994466405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G027082X + frequencyEdge 1) = N3.frac (1220937712629130753469) (312639066994466405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G027082F01U = N3.frac (1220937712629130753469) (312639066994466405000) := rfl
  have hInt9 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1220937712629130753469 : Int) * 312639066994466405000 = (1220937712629130753469 : Int) * 312639066994466405000 := rfl
  have hBridge12 : (q11EdgeS000G027082X + frequencyEdge 1) = q11EdgeS000G027082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G027082F01LogArgument_exact : q11EdgeS000G027082F01U ^ 2 + q11EdgeS000G027082Y ^ 2 = q11EdgeS000G027082F01LogArgument := by
  have hBridge1 : q11EdgeS000G027082F01U = N3.frac (1220937712629130753469) (312639066994466405000) := rfl
  have hInt2 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1220937712629130753469 : Int) * (1220937712629130753469 : Int) * (97743186211170453044118890673624025000000 : Int) = (1490688898120053869774359350816471655533961 : Int) * 312639066994466405000 * 312639066994466405000 := rfl
  have hBridge6 : (q11EdgeS000G027082F01U * q11EdgeS000G027082F01U) = N3.frac (1490688898120053869774359350816471655533961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01U ^ 2) = (q11EdgeS000G027082F01U * q11EdgeS000G027082F01U) := pow_two q11EdgeS000G027082F01U
  have hBridge8 : (q11EdgeS000G027082F01U ^ 2) = N3.frac (1490688898120053869774359350816471655533961) (97743186211170453044118890673624025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt10 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3019273972500000 : Int) * (3019273972500000 : Int) * (3909727448446818121764755626944961 : Int) = (9116015321015930756250000000000 : Int) * 62527813398893281 * 62527813398893281 := rfl
  have hBridge14 : (q11EdgeS000G027082Y * q11EdgeS000G027082Y) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G027082Y ^ 2) = (q11EdgeS000G027082Y * q11EdgeS000G027082Y) := pow_two q11EdgeS000G027082Y
  have hBridge16 : (q11EdgeS000G027082Y ^ 2) = N3.frac (9116015321015930756250000000000) (3909727448446818121764755626944961) := hBridge15.trans hBridge14
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3909727448446818121764755626944961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1490688898120053869774359350816471655533961 : Int) * 3909727448446818121764755626944961 + (9116015321015930756250000000000 : Int) * 97743186211170453044118890673624025000000) * (97743186211170453044118890673624025000000 : Int) = (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 * 3909727448446818121764755626944961 := rfl
  have hBridge21 : ((q11EdgeS000G027082F01U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G027082F01LogArgument = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := rfl
  have hInt23 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 = (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 := rfl
  have hBridge26 : ((q11EdgeS000G027082F01U ^ 2) + (q11EdgeS000G027082Y ^ 2)) = q11EdgeS000G027082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G027082F01AtanArgument_exact : q11EdgeS000G027082F01U / q11EdgeS000G027082Y = q11EdgeS000G027082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G027082F01U = N3.frac (1220937712629130753469) (312639066994466405000) := rfl
  have hBridge2 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
  have hInt3 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3019273972500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1220937712629130753469 : Int) * 62527813398893281 * (15096369862500000000 : Int) = (1220937712629130753469 : Int) * 312639066994466405000 * (3019273972500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G027082F01U / q11EdgeS000G027082Y) = N3.frac (1220937712629130753469) (15096369862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G027082F01AtanArgument = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hInt10 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1220937712629130753469 : Int) * 15096369862500000000 = (1220937712629130753469 : Int) * 15096369862500000000 := rfl
  have hBridge13 : (q11EdgeS000G027082F01U / q11EdgeS000G027082Y) = q11EdgeS000G027082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G027082F01LogK : Int := 4
def q11EdgeS000G027082F01LogDown : Rat := ((1048206286509 : Rat) / 1099511627776)
def q11EdgeS000G027082F01LogUp : Rat := ((524103143255 : Rat) / 549755813888)
def q11EdgeS000G027082F01LogY : Rat := ((-51305341267 : Rat) / 2147717914285)
theorem q11EdgeS000G027082F01LogK_exact : logRed q11EdgeS000G027082F01LogArgument = q11EdgeS000G027082F01LogK := by
  have hBridge1 : q11EdgeS000G027082F01LogArgument = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := rfl
  have hInt2 : (97743186211170453044118890673624025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (29868038230875029935732437508583501571641 : Int) * 1490916798503079268043265600816471655533961 + (-455589403854062567257126219265225149011622 : Int) * 97743186211170453044118890673624025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G027082F01LogArgument.num = (1490916798503079268043265600816471655533961 : Int) ∧ q11EdgeS000G027082F01LogArgument.den = (97743186211170453044118890673624025000000 : Nat) := N3.canonical hInt2 (29868038230875029935732437508583501571641) (-455589403854062567257126219265225149011622) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1490916798503079268043265600816471655533961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1490916798503079268043265600816471655533961 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1490916798503079268043265600816471655533961 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97743186211170453044118890673624025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97743186211170453044118890673624025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97743186211170453044118890673624025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563890979378727248705902250777984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1490916798503079268043265600816471655533961 : Int) * 1 * (1563890979378727248705902250777984400000000 : Int) = (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G027082F01LogArgument / pow2z (4 : Int)) = N3.frac (1490916798503079268043265600816471655533961) (1563890979378727248705902250777984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1563890979378727248705902250777984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563890979378727248705902250777984399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1490916798503079268043265600816471655533961 : Int) * 3 ≤ (4 : Int) * 1563890979378727248705902250777984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782813522005671190693812200662522633398117 rfl
  have hBridge42 : (q11EdgeS000G027082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1563890979378727248705902250777984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563890979378727248705902250777984399999999 rfl
  have hInt45 : (2 : Int) * 1563890979378727248705902250777984400000000 ≤ (1490916798503079268043265600816471655533961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1344968436751783306717992300893446166601883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G027082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G027082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G027082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1490916798503079268043265600816471655533961 : Int) - (Nat.log2 97743186211170453044118890673624025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G027082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G027082F01LogDown_exact : rdn (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK) = q11EdgeS000G027082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogArgument = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563890979378727248705902250777984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490916798503079268043265600816471655533961 : Int) * 1 * (1563890979378727248705902250777984400000000 : Int) = (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK) = N3.frac (1490916798503079268043265600816471655533961) (1563890979378727248705902250777984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563890979378727248705902250777984400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048206286509 : Int) * 1563890979378727248705902250777984400000000 ≤ (1490916798503079268043265600816471655533961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1204500877825304990089500473178557958900736 rfl
  have hInt18 : (1490916798503079268043265600816471655533961 : Int) * 1099511627776 < ((1048206286509 : Int)+1) * 1563890979378727248705902250777984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359390101553422258616401777599426441099263 rfl
  have hBridge19 : (rdn (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK)) = N3.frac (1048206286509) 1099511627776 := root129_rdn_cert (1048206286509 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F01LogDown = N3.frac (1048206286509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048206286509 : Int) * 1099511627776 = (1048206286509 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK)) = q11EdgeS000G027082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F01LogUp_exact : rup (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK) = q11EdgeS000G027082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G027082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G027082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G027082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogArgument = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := rfl
  have hInt10 : (97743186211170453044118890673624025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563890979378727248705902250777984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1490916798503079268043265600816471655533961 : Int) * 1 * (1563890979378727248705902250777984400000000 : Int) = (1490916798503079268043265600816471655533961 : Int) * 97743186211170453044118890673624025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK) = N3.frac (1490916798503079268043265600816471655533961) (1563890979378727248705902250777984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563890979378727248705902250777984400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048206286510 : Int)-1) * 1563890979378727248705902250777984400000000 < (1490916798503079268043265600816471655533961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204500877825304990089500473178557958900735 rfl
  have hInt18 : (1490916798503079268043265600816471655533961 : Int) * 1099511627776 ≤ (1048206286510 : Int) * 1563890979378727248705902250777984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359390101553422258616401777599426441099264 rfl
  have hBridge19 : (rup (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK)) = N3.frac (1048206286510) 1099511627776 := root129_rup_cert (1048206286510 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G027082F01LogUp = N3.frac (524103143255) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048206286510 : Int) * 549755813888 = (524103143255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G027082F01LogArgument / pow2z q11EdgeS000G027082F01LogK)) = q11EdgeS000G027082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G027082F01LogY_exact : logCoordinate q11EdgeS000G027082F01LogDown = q11EdgeS000G027082F01LogY := by
  have hBridge1 : q11EdgeS000G027082F01LogDown = N3.frac (1048206286509) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1048206286509 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-51305341267 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G027082F01LogDown - (1 : Rat)) = N3.frac (-51305341267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1048206286509 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2147717914285 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G027082F01LogDown + (1 : Rat)) = N3.frac (2147717914285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51305341267 : Int) * 1099511627776 * (2147717914285 : Int) = (-51305341267 : Int) * 1099511627776 * (2147717914285 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G027082F01LogDown - (1 : Rat)) / (q11EdgeS000G027082F01LogDown + (1 : Rat))) = N3.frac (-51305341267) (2147717914285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G027082F01LogDown = ((q11EdgeS000G027082F01LogDown - (1 : Rat)) / (q11EdgeS000G027082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G027082F01LogDown = N3.frac (-51305341267) (2147717914285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt23 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51305341267 : Int) * 2147717914285 = (-51305341267 : Int) * 2147717914285 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G027082F01LogDown = q11EdgeS000G027082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G027082F01LogH0 : Rat := ((1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612 : Rat) / 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125)
def q11EdgeS000G027082F01LogH1 : Rat := ((104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583 : Rat) / 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125)
def q11EdgeS000G027082F01LogH2 : Rat := ((13608295537894460728728851165550526164694951896215065687473855263189726312672 : Rat) / 68013742437016509194421176451093405851571654484482343597884752685322505578125)
def q11EdgeS000G027082F01LogH3 : Rat := ((2107351387506481061873484840674151195361395024198623 : Rat) / 14744912278547695490623145557701697874741812660933125)
def q11EdgeS000G027082F01LogH4 : Rat := ((50763304775130526676161076 : Rat) / 456656531694730350099061275)
def q11EdgeS000G027082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F01LogP1 : Rat := ((2632238042523333165289 : Rat) / 4612692239340710607061225)
def q11EdgeS000G027082F01LogP2 : Rat := ((6928677112507068696901837050167403794453521 : Rat) / 21276929694874019466988666028429578462830898500625)
def q11EdgeS000G027082F01LogP3 : Rat := ((18237927479901826742446156054672309667318708692128632286921032569 : Rat) / 98143928480543303310853068471996256640074537495645517457265155390075765625)
def q11EdgeS000G027082F01LogP4 : Rat := ((48006566529379291093127966023874699969063181113595346240482795511903536708323029297441 : Rat) / 452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625)
def q11EdgeS000G027082F01LogP5 : Rat := ((126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449 : Rat) / 2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625)
def q11EdgeS000G027082F01LogP6 : Rat := ((332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761 : Rat) / 9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625)
theorem q11EdgeS000G027082F01LogH6_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 6 0 = q11EdgeS000G027082F01LogH6 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G027082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G027082F01LogH5_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 5 1 = q11EdgeS000G027082F01LogH5 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4612692239340710607061225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH6)) = q11EdgeS000G027082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 5 0 q11EdgeS000G027082F01LogH6 q11EdgeS000G027082F01LogH5 q11EdgeS000G027082F01LogH6_exact hBridge32
theorem q11EdgeS000G027082F01LogH4_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 4 2 = q11EdgeS000G027082F01LogH4 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH4 = N3.frac (50763304775130526676161076) (456656531694730350099061275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50739614632747816677673475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (1 : Int) * (50739614632747816677673475 : Int) = (2632238042523333165289 : Int) * 4612692239340710607061225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH5) = N3.frac (2632238042523333165289) (50739614632747816677673475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50739614632747816677673475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (456656531694730350099061275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50739614632747816677673475 + (2632238042523333165289 : Int) * 9) * (456656531694730350099061275 : Int) = (50763304775130526676161076 : Int) * 9 * 50739614632747816677673475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH5)) = N3.frac (50763304775130526676161076) (456656531694730350099061275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (456656531694730350099061275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (456656531694730350099061275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50763304775130526676161076 : Int) * 456656531694730350099061275 = (50763304775130526676161076 : Int) * 456656531694730350099061275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH5)) = q11EdgeS000G027082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 4 1 q11EdgeS000G027082F01LogH5 q11EdgeS000G027082F01LogH4 q11EdgeS000G027082F01LogH5_exact hBridge32
theorem q11EdgeS000G027082F01LogH3_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 3 3 = q11EdgeS000G027082F01LogH3 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH3 = N3.frac (2107351387506481061873484840674151195361395024198623) (14744912278547695490623145557701697874741812660933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH4 = N3.frac (50763304775130526676161076) (456656531694730350099061275) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (456656531694730350099061275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2106416039792527927231877936814528267820258951561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (50763304775130526676161076 : Int) * (2106416039792527927231877936814528267820258951561875 : Int) = (133621101993304948800986265660418220162296090964 : Int) * 4612692239340710607061225 * 456656531694730350099061275 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH4) = N3.frac (133621101993304948800986265660418220162296090964) (2106416039792527927231877936814528267820258951561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2106416039792527927231877936814528267820258951561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14744912278547695490623145557701697874741812660933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2106416039792527927231877936814528267820258951561875 + (133621101993304948800986265660418220162296090964 : Int) * 7) * (14744912278547695490623145557701697874741812660933125 : Int) = (2107351387506481061873484840674151195361395024198623 : Int) * 7 * 2106416039792527927231877936814528267820258951561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH4)) = N3.frac (2107351387506481061873484840674151195361395024198623) (14744912278547695490623145557701697874741812660933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14744912278547695490623145557701697874741812660933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14744912278547695490623145557701697874741812660933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2107351387506481061873484840674151195361395024198623 : Int) * 14744912278547695490623145557701697874741812660933125 = (2107351387506481061873484840674151195361395024198623 : Int) * 14744912278547695490623145557701697874741812660933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH4)) = q11EdgeS000G027082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 3 2 q11EdgeS000G027082F01LogH4 q11EdgeS000G027082F01LogH3 q11EdgeS000G027082F01LogH4_exact hBridge32
theorem q11EdgeS000G027082F01LogH2_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 2 4 = q11EdgeS000G027082F01LogH2 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH2 = N3.frac (13608295537894460728728851165550526164694951896215065687473855263189726312672) (68013742437016509194421176451093405851571654484482343597884752685322505578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH3 = N3.frac (2107351387506481061873484840674151195361395024198623) (14744912278547695490623145557701697874741812660933125) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14744912278547695490623145557701697874741812660933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (2107351387506481061873484840674151195361395024198623 : Int) * (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) = (5547050491158889844615875331844994380620999318596967896904726125225197047 : Int) * 4612692239340710607061225 * 14744912278547695490623145557701697874741812660933125 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH3) = N3.frac (5547050491158889844615875331844994380620999318596967896904726125225197047) (68013742437016509194421176451093405851571654484482343597884752685322505578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68013742437016509194421176451093405851571654484482343597884752685322505578125 + (5547050491158889844615875331844994380620999318596967896904726125225197047 : Int) * 5) * (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) = (13608295537894460728728851165550526164694951896215065687473855263189726312672 : Int) * 5 * 68013742437016509194421176451093405851571654484482343597884752685322505578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH3)) = N3.frac (13608295537894460728728851165550526164694951896215065687473855263189726312672) (68013742437016509194421176451093405851571654484482343597884752685322505578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13608295537894460728728851165550526164694951896215065687473855263189726312672 : Int) * 68013742437016509194421176451093405851571654484482343597884752685322505578125 = (13608295537894460728728851165550526164694951896215065687473855263189726312672 : Int) * 68013742437016509194421176451093405851571654484482343597884752685322505578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH3)) = q11EdgeS000G027082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 2 3 q11EdgeS000G027082F01LogH3 q11EdgeS000G027082F01LogH2 q11EdgeS000G027082F01LogH3_exact hBridge32
theorem q11EdgeS000G027082F01LogH1_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 1 5 = q11EdgeS000G027082F01LogH1 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH1 = N3.frac (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583) (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH2 = N3.frac (13608295537894460728728851165550526164694951896215065687473855263189726312672) (68013742437016509194421176451093405851571654484482343597884752685322505578125) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68013742437016509194421176451093405851571654484482343597884752685322505578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (13608295537894460728728851165550526164694951896215065687473855263189726312672 : Int) * (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) = (35820273208746324489269607320503510101710543518606554213063387649084667377100556705980248271242208 : Int) * 4612692239340710607061225 * 68013742437016509194421176451093405851571654484482343597884752685322505578125 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH2) = N3.frac (35820273208746324489269607320503510101710543518606554213063387649084667377100556705980248271242208) (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 + (35820273208746324489269607320503510101710543518606554213063387649084667377100556705980248271242208 : Int) * 3) * (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) = (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583 : Int) * 3 * 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH2)) = N3.frac (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583) (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583 : Int) * 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 = (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583 : Int) * 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH2)) = q11EdgeS000G027082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 1 4 q11EdgeS000G027082F01LogH2 q11EdgeS000G027082F01LogH1 q11EdgeS000G027082F01LogH2_exact hBridge32
theorem q11EdgeS000G027082F01LogH0_exact : hsum (q11EdgeS000G027082F01LogY ^ 2) 0 6 = q11EdgeS000G027082F01LogH0 := by
  have hBridge1 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt2 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge6 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge8 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G027082F01LogH0 = N3.frac (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612) (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G027082F01LogH1 = N3.frac (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583) (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125) := rfl
  have hInt19 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2632238042523333165289 : Int) * (104611307575790080241222735677509427527887154957707198661932750534933031394874767397145221940236476583 : Int) * (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) = (275361863479104014135838389403297349874329383799133324537612620405556986927870197856186798263329132878201135765358116927487 : Int) * 4612692239340710607061225 * 313726461907744001750200398210566772053356333242565776323159061441851840182493000521317725075895703125 := rfl
  have hBridge23 : ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH1) = N3.frac (275361863479104014135838389403297349874329383799133324537612620405556986927870197856186798263329132878201135765358116927487) (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 + (275361863479104014135838389403297349874329383799133324537612620405556986927870197856186798263329132878201135765358116927487 : Int) * 1) * (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) = (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612 : Int) * 1 * 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH1)) = N3.frac (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612) (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612 : Int) * 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 = (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612 : Int) * 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G027082F01LogY ^ 2) * q11EdgeS000G027082F01LogH1)) = q11EdgeS000G027082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 0 5 q11EdgeS000G027082F01LogH1 q11EdgeS000G027082F01LogH0 q11EdgeS000G027082F01LogH1_exact hBridge32
theorem q11EdgeS000G027082F01LogP0_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F01LogP0 := by
  have hBridge1 : q11EdgeS000G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G027082F01LogP1_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F01LogP1 := by
  have hBridge1 : q11EdgeS000G027082F01LogP1 = N3.frac (2632238042523333165289) (4612692239340710607061225) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2632238042523333165289 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 1 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP0 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2632238042523333165289 : Int) * 4612692239340710607061225 = (2632238042523333165289 : Int) * 4612692239340710607061225 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP0 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 0 q11EdgeS000G027082F01LogP0 q11EdgeS000G027082F01LogP1 q11EdgeS000G027082F01LogP0_exact hBridge19
theorem q11EdgeS000G027082F01LogP2_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F01LogP2 := by
  have hBridge1 : q11EdgeS000G027082F01LogP2 = N3.frac (6928677112507068696901837050167403794453521) (21276929694874019466988666028429578462830898500625) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP1 = N3.frac (2632238042523333165289) (4612692239340710607061225) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21276929694874019466988666028429578462830898500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2632238042523333165289 : Int) * (2632238042523333165289 : Int) * (21276929694874019466988666028429578462830898500625 : Int) = (6928677112507068696901837050167403794453521 : Int) * 4612692239340710607061225 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP1 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (6928677112507068696901837050167403794453521) (21276929694874019466988666028429578462830898500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21276929694874019466988666028429578462830898500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21276929694874019466988666028429578462830898500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6928677112507068696901837050167403794453521 : Int) * 21276929694874019466988666028429578462830898500625 = (6928677112507068696901837050167403794453521 : Int) * 21276929694874019466988666028429578462830898500625 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP1 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 1 q11EdgeS000G027082F01LogP1 q11EdgeS000G027082F01LogP2 q11EdgeS000G027082F01LogP1_exact hBridge19
theorem q11EdgeS000G027082F01LogP3_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F01LogP3 := by
  have hBridge1 : q11EdgeS000G027082F01LogP3 = N3.frac (18237927479901826742446156054672309667318708692128632286921032569) (98143928480543303310853068471996256640074537495645517457265155390075765625) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP2 = N3.frac (6928677112507068696901837050167403794453521) (21276929694874019466988666028429578462830898500625) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (21276929694874019466988666028429578462830898500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98143928480543303310853068471996256640074537495645517457265155390075765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6928677112507068696901837050167403794453521 : Int) * (2632238042523333165289 : Int) * (98143928480543303310853068471996256640074537495645517457265155390075765625 : Int) = (18237927479901826742446156054672309667318708692128632286921032569 : Int) * 21276929694874019466988666028429578462830898500625 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP2 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (18237927479901826742446156054672309667318708692128632286921032569) (98143928480543303310853068471996256640074537495645517457265155390075765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98143928480543303310853068471996256640074537495645517457265155390075765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98143928480543303310853068471996256640074537495645517457265155390075765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18237927479901826742446156054672309667318708692128632286921032569 : Int) * 98143928480543303310853068471996256640074537495645517457265155390075765625 = (18237927479901826742446156054672309667318708692128632286921032569 : Int) * 98143928480543303310853068471996256640074537495645517457265155390075765625 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP2 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 2 q11EdgeS000G027082F01LogP2 q11EdgeS000G027082F01LogP3 q11EdgeS000G027082F01LogP2_exact hBridge19
theorem q11EdgeS000G027082F01LogP4_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F01LogP4 := by
  have hBridge1 : q11EdgeS000G027082F01LogP4 = N3.frac (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441) (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP3 = N3.frac (18237927479901826742446156054672309667318708692128632286921032569) (98143928480543303310853068471996256640074537495645517457265155390075765625) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (98143928480543303310853068471996256640074537495645517457265155390075765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18237927479901826742446156054672309667318708692128632286921032569 : Int) * (2632238042523333165289 : Int) * (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 : Int) = (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441 : Int) * 98143928480543303310853068471996256640074537495645517457265155390075765625 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP3 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441) (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441 : Int) * 452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 = (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441 : Int) * 452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP3 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 3 q11EdgeS000G027082F01LogP3 q11EdgeS000G027082F01LogP4 q11EdgeS000G027082F01LogP3_exact hBridge19
theorem q11EdgeS000G027082F01LogP5_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F01LogP5 := by
  have hBridge1 : q11EdgeS000G027082F01LogP5 = N3.frac (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449) (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP4 = N3.frac (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441) (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48006566529379291093127966023874699969063181113595346240482795511903536708323029297441 : Int) * (2632238042523333165289 : Int) * (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 : Int) = (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449 : Int) * 452707737240611835137374311992159844232837421706444121678440204100796306179643579395840873125390625 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP4 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449) (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449 : Int) * 2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 = (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449 : Int) * 2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP4 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 4 q11EdgeS000G027082F01LogP4 q11EdgeS000G027082F01LogP5 q11EdgeS000G027082F01LogP4_exact hBridge19
theorem q11EdgeS000G027082F01LogP6_exact : (q11EdgeS000G027082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F01LogP6 := by
  have hBridge1 : q11EdgeS000G027082F01LogP6 = N3.frac (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761) (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625) := rfl
  have hBridge2 : q11EdgeS000G027082F01LogP5 = N3.frac (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449) (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625) := rfl
  have hBridge3 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hInt4 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge8 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge10 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge9.trans hBridge8
  have hInt11 : (2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126364710709559509078800224562340048835105122907876618716565831212071120724783136684605228323844880397725449 : Int) * (2632238042523333165289 : Int) * (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 : Int) = (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761 : Int) * 2088201466259263815526276382377795532171599986075400410098385806733939357336858378623270973169931325087331559412961416015625 * 4612692239340710607061225 := rfl
  have hBridge15 : (q11EdgeS000G027082F01LogP5 * (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761) (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761 : Int) * 9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 = (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761 : Int) * 9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 := rfl
  have hBridge19 : (q11EdgeS000G027082F01LogP5 * (q11EdgeS000G027082F01LogY ^ 2)) = q11EdgeS000G027082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01LogY ^ 2) 5 q11EdgeS000G027082F01LogP5 q11EdgeS000G027082F01LogP6 q11EdgeS000G027082F01LogP5_exact hBridge19
def q11EdgeS000G027082F01LogPositive : QI := ⟨((2995952604517 : Rat) / 1099511627776), ((2995952604519 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F01LogPositive_exact : logPos q11EdgeS000G027082F01LogArgument q11EdgeS000G027082F01LogK = q11EdgeS000G027082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G027082F01LogArgument q11EdgeS000G027082F01LogK q11EdgeS000G027082F01LogDown q11EdgeS000G027082F01LogUp q11EdgeS000G027082F01LogY q11EdgeS000G027082F01LogH0 q11EdgeS000G027082F01LogP6 q11EdgeS000G027082F01LogPositive
    q11EdgeS000G027082F01LogDown_exact q11EdgeS000G027082F01LogUp_exact q11EdgeS000G027082F01LogY_exact q11EdgeS000G027082F01LogH0_exact q11EdgeS000G027082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01LogDown = N3.frac (1048206286509) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F01LogUp = N3.frac (524103143255) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G027082F01LogY = N3.frac (-51305341267) (2147717914285) := rfl
  have hBridge7 : q11EdgeS000G027082F01LogH0 = N3.frac (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612) (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125) := rfl
  have hBridge8 : q11EdgeS000G027082F01LogP6 = N3.frac (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761) (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1048206286509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048206286508 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G027082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2147717914285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147717914284 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51305341267 : Int) * 1 < (0 : Int) * 2147717914285 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51305341266 rfl
  have hBridge16 : q11EdgeS000G027082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G027082F01LogY) = N3.frac (51305341267) (2147717914285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51305341267) (2147717914285))
  have hInt18 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51305341267 : Int) * (1447398977981148928173845371377215601144793119734051617522718976687025531621370726583782971205025737418398971808947619415755612 : Int) * (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) = (-74259298514829864452710407882196400204970166888069110517596454224664861950976524957704734405537079683769290813419969938252576830330440404 : Int) * 2147717914285 * 1447123616117669824159709532987812303794918790350252484198181364066619974634442856385926784406762408285520770673182261298828125 := rfl
  have hBridge22 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0) = N3.frac (-74259298514829864452710407882196400204970166888069110517596454224664861950976524957704734405537079683769290813419969938252576830330440404) (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74259298514829864452710407882196400204970166888069110517596454224664861950976524957704734405537079683769290813419969938252576830330440404 : Int) * (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) = (-148518597029659728905420815764392800409940333776138221035192908449329723901953049915409468811074159367538581626839939876505153660660880808 : Int) * 1 * 3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) = N3.frac (-148518597029659728905420815764392800409940333776138221035192908449329723901953049915409468811074159367538581626839939876505153660660880808) (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20687314423748533998998580143871346452377143174778882069193137468481187057554876759374903492994488732190787656183498279432985696889524808311546174575753173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51305341267 : Int) * (332621998762158196896524901848251731130594912048844898420512251336579550769505275615590044495364777305949314342510146461158739761 : Int) * (20687314423748533998998580143871346452377143174778882069193137468481187057554876759374903492994488732190787656183498279432985696889524808311546174575753173828125 : Int) = (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 2147717914285 * 9632230697593998952966916698295870894972113162581661931352388867789532359525153188674401881541639083218738062575082628658042262677696677929931640625 := rfl
  have hBridge32 : ((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) = N3.frac (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187) (20687314423748533998998580143871346452377143174778882069193137468481187057554876759374903492994488732190787656183498279432985696889524808311546174575753173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2147717914285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51305341267 : Int) * (-51305341267 : Int) * (4612692239340710607061225 : Int) = (2632238042523333165289 : Int) * 2147717914285 * 2147717914285 := rfl
  have hBridge37 : (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) = N3.frac (2632238042523333165289) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G027082F01LogY ^ 2) = (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogY) := pow_two q11EdgeS000G027082F01LogY
  have hBridge39 : (q11EdgeS000G027082F01LogY ^ 2) = N3.frac (2632238042523333165289) (4612692239340710607061225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4612692239340710607061225 - (2632238042523333165289 : Int) * 1) * (4612692239340710607061225 : Int) = (4610060001298187273895936 : Int) * 1 * 4612692239340710607061225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2)) = N3.frac (4610060001298187273895936) (4612692239340710607061225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20687314423748533998998580143871346452377143174778882069193137468481187057554876759374903492994488732190787656183498279432985696889524808311546174575753173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4612692239340710607061225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20675509184378908154142713256901084447332397117636468905693091270002004233336827737093789445350839770856045790562678127561236250601723472019170367897600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4610060001298187273895936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 4612692239340710607061225 * (20675509184378908154142713256901084447332397117636468905693091270002004233336827737093789445350839770856045790562678127561236250601723472019170367897600000000000 : Int) = (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 20687314423748533998998580143871346452377143174778882069193137468481187057554876759374903492994488732190787656183498279432985696889524808311546174575753173828125 * (4610060001298187273895936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))) = N3.frac (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187) (20675509184378908154142713256901084447332397117636468905693091270002004233336827737093789445350839770856045790562678127561236250601723472019170367897600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20675509184378908154142713256901084447332397117636468905693091270002004233336827737093789445350839770856045790562678127561236250601723472019170367897600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * (10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 : Int) = (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 1 * 20675509184378908154142713256901084447332397117636468905693091270002004233336827737093789445350839770856045790562678127561236250601723472019170367897600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2)))) = N3.frac (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187) (10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G027082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G027082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G027082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G027082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((524103143255 : Int) * 1099511627776 - (1048206286509 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048206286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1048206286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1048206286509 : Int) = (1 : Int) * 1099511627776 * (1048206286509 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) / q11EdgeS000G027082F01LogDown) = N3.frac (1) (1048206286509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148518597029659728905420815764392800409940333776138221035192908449329723901953049915409468811074159367538581626839939876505153660660880808 : Int) * 10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 - (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625) * (477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000 : Int) = (-22822654787178602748738659749591453552639090648214280392390828994639321801841617256730349330009105081318125242562877339730247897243882929549659368938616695247249 : Int) * 3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 * 10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) = N3.frac (-22822654787178602748738659749591453552639090648214280392390828994639321801841617256730349330009105081318125242562877339730247897243882929549659368938616695247249) (477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G027082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22822654787178602748738659749591453552639090648214280392390828994639321801841617256730349330009105081318125242562877339730247897243882929549659368938616695247249 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000) * (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Int) = (63543825008249038120367587110862396559179957959396327040576826162797199602157750951158901356077209257675418399689137143530383887776855332994543214119362430167023216469971 : Int) * 477604262159152778360696676234415050733378373417402431721510408337046297790080720726866536187604398706774657761997864746664557388899812203642835498434560000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogK : Rat) * L2.lo)) = N3.frac (63543825008249038120367587110862396559179957959396327040576826162797199602157750951158901356077209257675418399689137143530383887776855332994543214119362430167023216469971) (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148518597029659728905420815764392800409940333776138221035192908449329723901953049915409468811074159367538581626839939876505153660660880808 : Int) * 10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 + (17065285159404177857217590375688234112978699707399837686616330327777690732723020622214740738402404699333186441747140789599901503697747017187 : Int) * 3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625) * (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) = (-114113273935893013735809137004312537593160926487503437801757985708377883997991341672218453531527489879127415991672475727559307350132235602953142349984724354295851 : Int) * 3108013314520808843878574060920015645431483774791999449985257999823317297711605216840200466432808620572522272355252801620379015739697265625 * 10337754592189454077071356628450542223666198558818234452846545635001002116668413868546894722675419885428022895281339063780618125300861736009585183948800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) = N3.frac (-114113273935893013735809137004312537593160926487503437801757985708377883997991341672218453531527489879127415991672475727559307350132235602953142349984724354295851) (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048206286509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-114113273935893013735809137004312537593160926487503437801757985708377883997991341672218453531527489879127415991672475727559307350132235602953142349984724354295851 : Int) * 1048206286509 + (1 : Int) * 2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000) * (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) = (-114113273933614815883410299944741159180486301827204932479690996167661225516265300657280437097011581704379621421981022977735748407963164041613124173165524354295851 : Int) * 2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 * 1048206286509 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) / q11EdgeS000G027082F01LogDown)) = N3.frac (-114113273933614815883410299944741159180486301827204932479690996167661225516265300657280437097011581704379621421981022977735748407963164041613124173165524354295851) (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G027082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-114113273933614815883410299944741159180486301827204932479690996167661225516265300657280437097011581704379621421981022977735748407963164041613124173165524354295851 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000) * (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Int) = (63543825008271286146440195353503013396581550585749400971210915188909342494026627843669763030968181504909288863698760695239866155682091738278414931104768244288246367934509 : Int) * 2388021310795763891803483381172075253666891867087012158607552041685231488950403603634332680938021993533873288809989323733322786944499061018214177492172800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) / q11EdgeS000G027082F01LogDown)) + ((q11EdgeS000G027082F01LogK : Rat) * L2.hi)) = N3.frac (63543825008271286146440195353503013396581550585749400971210915188909342494026627843669763030968181504909288863698760695239866155682091738278414931104768244288246367934509) (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2995952604517 : Int) * 23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 ≤ (63543825008249038120367587110862396559179957959396327040576826162797199602157750951158901356077209257675418399689137143530383887776855332994543214119362430167023216469971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4786751045720965964217014537375686069666662958651411314270474202383673030835099574940455470628519069063508870613641534816112904729629942404119868018824297281026833514496 rfl
  have hInt115 : (63543825008249038120367587110862396559179957959396327040576826162797199602157750951158901356077209257675418399689137143530383887776855332994543214119362430167023216469971 : Int) * 1099511627776 < ((2995952604517 : Int)+1) * 23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18533769567518915791676377856882861329424077930870191797131401204698665728446185616801074616656851961540722465421410454767117436525243700351877959053175702718973166485503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogK : Rat) * L2.lo))) = N3.frac (2995952604517) 1099511627776 := root129_rdn_cert (2995952604517 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2995952604519 : Int)-1) * 23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 < (63543825008271286146440195353503013396581550585749400971210915188909342494026627843669763030968181504909288863698760695239866155682091738278414931104768244288246367934509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5928193794377461440063013607255365486883194041887545138329398553558121109123918302945528266696775282408892603657945383927484251239395201839656361307378552191801553321983 rfl
  have hInt119 : (63543825008271286146440195353503013396581550585749400971210915188909342494026627843669763030968181504909288863698760695239866155682091738278414931104768244288246367934509 : Int) * 1099511627776 ≤ (2995952604519 : Int) * 23320520613239881755893392394258547399090740889521603111401875407082338759281285191741530087285371030604231336035051989583230341254873642755997827072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17392326818862420315830378787003181912207546847634057973072476853524217650157366888796001820588595748195338732377106605655746090015478440916341465764621447808198446678016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) / q11EdgeS000G027082F01LogDown)) + ((q11EdgeS000G027082F01LogK : Rat) * L2.hi))) = N3.frac (2995952604519) 1099511627776 := root129_rup_cert (2995952604519 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G027082F01LogPositive.lo = N3.frac (2995952604517) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G027082F01LogPositive.hi = N3.frac (2995952604519) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2995952604517 : Int) * 1099511627776 = (2995952604517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogK : Rat) * L2.lo))) = q11EdgeS000G027082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2995952604519 : Int) * 1099511627776 = (2995952604519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G027082F01LogY * q11EdgeS000G027082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G027082F01LogY) * q11EdgeS000G027082F01LogP6) / ((1 : Rat) - (q11EdgeS000G027082F01LogY ^ 2))))) + ((q11EdgeS000G027082F01LogUp - q11EdgeS000G027082F01LogDown) / q11EdgeS000G027082F01LogDown)) + ((q11EdgeS000G027082F01LogK : Rat) * L2.hi))) = q11EdgeS000G027082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G027082F01LogValue : QI := ⟨((2995952604517 : Rat) / 1099511627776), ((2995952604519 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G027082F01LogValue_exact : logI q11EdgeS000G027082F01LogArgument = q11EdgeS000G027082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G027082F01LogArgument q11EdgeS000G027082F01LogK q11EdgeS000G027082F01LogPositive q11EdgeS000G027082F01LogValue q11EdgeS000G027082F01LogK_exact q11EdgeS000G027082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01LogArgument = N3.frac (1490916798503079268043265600816471655533961) (97743186211170453044118890673624025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97743186211170453044118890673624025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97743186211170453044118890673624024999999 rfl
  have hInt7 : (0 : Int) * 97743186211170453044118890673624025000000 < (1490916798503079268043265600816471655533961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1490916798503079268043265600816471655533960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G027082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F01LogPositive.lo = N3.frac (2995952604517) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G027082F01LogPositive.hi = N3.frac (2995952604519) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G027082F01LogValue.lo = N3.frac (2995952604517) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G027082F01LogValue.hi = N3.frac (2995952604519) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2995952604517 : Int) * 1099511627776 = (2995952604517 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G027082F01LogPositive.lo = q11EdgeS000G027082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2995952604519 : Int) * 1099511627776 = (2995952604519 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G027082F01LogPositive.hi = q11EdgeS000G027082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G027082F01AtanMagnitude : Rat := ((1220937712629130753469 : Rat) / 15096369862500000000)
def q11EdgeS000G027082F01AtanReduced : Rat := ((15096369862500000000 : Rat) / 1220937712629130753469)
def q11EdgeS000G027082F01AtanRatio : Rat := ((15096369862500000000 : Rat) / 1220937712629130753469)
def q11EdgeS000G027082F01AtanDown : Rat := ((13594988531 : Rat) / 1099511627776)
def q11EdgeS000G027082F01AtanUp : Rat := ((3398747133 : Rat) / 274877906944)
def q11EdgeS000G027082F01AtanIndex : Nat := 0
theorem q11EdgeS000G027082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G027082F01AtanArgument = q11EdgeS000G027082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G027082F01AtanArgument = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (0 : Int) * 15096369862500000000 ≤ (1220937712629130753469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220937712629130753469 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G027082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G027082F01AtanMagnitude = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220937712629130753469 : Int) * 15096369862500000000 = (1220937712629130753469 : Int) * 15096369862500000000 := rfl
  have hBridge11 : q11EdgeS000G027082F01AtanArgument = q11EdgeS000G027082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G027082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G027082F01AtanMagnitude = q11EdgeS000G027082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G027082F01AtanMagnitude = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt5 : (1 : Int) * 15096369862500000000 < (1220937712629130753469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205841342766630753468 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15096369862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15096369862500000000 * (1220937712629130753469 : Int) = (15096369862500000000 : Int) * 1 * (1220937712629130753469 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G027082F01AtanMagnitude) = N3.frac (15096369862500000000) (1220937712629130753469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G027082F01AtanReduced = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hInt14 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15096369862500000000 : Int) * 1220937712629130753469 = (15096369862500000000 : Int) * 1220937712629130753469 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G027082F01AtanMagnitude) = q11EdgeS000G027082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G027082F01AtanIndex_exact : atIdx q11EdgeS000G027082F01AtanReduced = q11EdgeS000G027082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G027082F01AtanReduced = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1220937712629130753469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220937712629130753468 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15096369862500000000 : Int) * 8 < (1 : Int) * 1220937712629130753469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100166753729130753468 rfl
  have hBridge13 : q11EdgeS000G027082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G027082F01AtanIndex]
theorem q11EdgeS000G027082F01AtanRatio_exact : (q11EdgeS000G027082F01AtanReduced - (q11EdgeS000G027082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G027082F01AtanReduced * ((q11EdgeS000G027082F01AtanIndex : Rat) / 4)) = q11EdgeS000G027082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G027082F01AtanReduced = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G027082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G027082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G027082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15096369862500000000 : Int) * 1 - (0 : Int) * 1220937712629130753469) * (1220937712629130753469 : Int) = (15096369862500000000 : Int) * 1220937712629130753469 * 1 := rfl
  have hBridge16 : (q11EdgeS000G027082F01AtanReduced - ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15096369862500000000) (1220937712629130753469) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15096369862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1220937712629130753469 * 1 := rfl
  have hBridge22 : (q11EdgeS000G027082F01AtanReduced * ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G027082F01AtanReduced * ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15096369862500000000 : Int) * 1 * (1220937712629130753469 : Int) = (15096369862500000000 : Int) * 1220937712629130753469 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F01AtanReduced - ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F01AtanReduced * ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15096369862500000000) (1220937712629130753469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G027082F01AtanRatio = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hInt35 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1220937712629130753469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15096369862500000000 : Int) * 1220937712629130753469 = (15096369862500000000 : Int) * 1220937712629130753469 := rfl
  have hBridge38 : ((q11EdgeS000G027082F01AtanReduced - ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G027082F01AtanReduced * ((q11EdgeS000G027082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G027082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G027082F01AtanDown_exact : rdn q11EdgeS000G027082F01AtanRatio = q11EdgeS000G027082F01AtanDown := by
  have hBridge1 : q11EdgeS000G027082F01AtanRatio = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hInt2 : 0 < (1220937712629130753469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13594988531 : Int) * 1220937712629130753469 ≤ (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767517850889556535961 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 < ((13594988531 : Int)+1) * 1220937712629130753469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453419861739574217507 rfl
  have hBridge5 : (rdn q11EdgeS000G027082F01AtanRatio) = N3.frac (13594988531) 1099511627776 := root129_rdn_cert (13594988531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13594988531 : Int) * 1099511627776 = (13594988531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G027082F01AtanRatio) = q11EdgeS000G027082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G027082F01AtanUp_exact : rup q11EdgeS000G027082F01AtanRatio = q11EdgeS000G027082F01AtanUp := by
  have hBridge1 : q11EdgeS000G027082F01AtanRatio = N3.frac (15096369862500000000) (1220937712629130753469) := rfl
  have hInt2 : 0 < (1220937712629130753469 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13594988532 : Int)-1) * 1220937712629130753469 < (15096369862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767517850889556535960 rfl
  have hInt4 : (15096369862500000000 : Int) * 1099511627776 ≤ (13594988532 : Int) * 1220937712629130753469 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 453419861739574217508 rfl
  have hBridge5 : (rup q11EdgeS000G027082F01AtanRatio) = N3.frac (13594988532) 1099511627776 := root129_rup_cert (13594988532 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G027082F01AtanUp = N3.frac (3398747133) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13594988532 : Int) * 274877906944 = (3398747133 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G027082F01AtanRatio) = q11EdgeS000G027082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G027082F01AtanH0 : Rat := ((8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G027082F01AtanH1 : Rat := ((2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G027082F01AtanH2 : Rat := ((1224291322309747575770752712269362404386036022341653643490328558595726604893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G027082F01AtanH3 : Rat := ((144671459509590739385930860660598703343133459788975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G027082F01AtanH4 : Rat := ((13296520602342498727926287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G027082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G027082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G027082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G027082F01AtanP1 : Rat := ((184823713158021537961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G027082F01AtanP2 : Rat := ((34159804945518623784815744845559764037521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G027082F01AtanP3 : Rat := ((6313541990784499672498385728461705872321614870622327329834681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G027082F01AtanP4 : Rat := ((1166892273915878627683555964008597985737716883182319841280289620436191811495825441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G027082F01AtanP5 : Rat := ((215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G027082F01AtanP6 : Rat := ((39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G027082F01AtanH6_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 6 0 = q11EdgeS000G027082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G027082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G027082F01AtanH5_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 5 1 = q11EdgeS000G027082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-184823713158021537961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH6)) = q11EdgeS000G027082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 5 0 q11EdgeS000G027082F01AtanH6 q11EdgeS000G027082F01AtanH5 q11EdgeS000G027082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c217ee872e6c9c6f : q11EdgeS000G027082F01AtanH4 = N3.frac (13296520602342498727926287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanH4_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 4 2 = q11EdgeS000G027082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH4 = N3.frac (13296520602342498727926287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c217ee872e6c9c6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184823713158021537961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-184823713158021537961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH5) = N3.frac (-184823713158021537961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-184823713158021537961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296520602342498727926287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH5)) = N3.frac (13296520602342498727926287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296520602342498727926287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296520602342498727926287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH5)) = q11EdgeS000G027082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 4 1 q11EdgeS000G027082F01AtanH5 q11EdgeS000G027082F01AtanH4 q11EdgeS000G027082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b5113d0ac6a6b366 : q11EdgeS000G027082F01AtanH3 = N3.frac (144671459509590739385930860660598703343133459788975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanH3_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 3 3 = q11EdgeS000G027082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH3 = N3.frac (144671459509590739385930860660598703343133459788975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5113d0ac6a6b366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH4 = N3.frac (13296520602342498727926287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c217ee872e6c9c6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-184823713158021537961 : Int) * (13296520602342498727926287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2457512309807073747705396901902228971980280807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH4) = N3.frac (-2457512309807073747705396901902228971980280807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2457512309807073747705396901902228971980280807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671459509590739385930860660598703343133459788975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH4)) = N3.frac (144671459509590739385930860660598703343133459788975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671459509590739385930860660598703343133459788975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671459509590739385930860660598703343133459788975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH4)) = q11EdgeS000G027082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 3 2 q11EdgeS000G027082F01AtanH4 q11EdgeS000G027082F01AtanH3 q11EdgeS000G027082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af532a4a10af88bf : q11EdgeS000G027082F01AtanH2 = N3.frac (1224291322309747575770752712269362404386036022341653643490328558595726604893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanH2_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 2 4 = q11EdgeS000G027082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH2 = N3.frac (1224291322309747575770752712269362404386036022341653643490328558595726604893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af532a4a10af88bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH3 = N3.frac (144671459509590739385930860660598703343133459788975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b5113d0ac6a6b366
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-184823713158021537961 : Int) * (144671459509590739385930860660598703343133459788975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26738716334552926094491149096025416482063638630058897588907780011779975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH3) = N3.frac (-26738716334552926094491149096025416482063638630058897588907780011779975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26738716334552926094491149096025416482063638630058897588907780011779975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224291322309747575770752712269362404386036022341653643490328558595726604893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH3)) = N3.frac (1224291322309747575770752712269362404386036022341653643490328558595726604893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224291322309747575770752712269362404386036022341653643490328558595726604893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224291322309747575770752712269362404386036022341653643490328558595726604893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH3)) = q11EdgeS000G027082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 2 3 q11EdgeS000G027082F01AtanH3 q11EdgeS000G027082F01AtanH2 q11EdgeS000G027082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f34579f663b8bdea : q11EdgeS000G027082F01AtanH1 = N3.frac (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanH1_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 1 5 = q11EdgeS000G027082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH1 = N3.frac (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f34579f663b8bdea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH2 = N3.frac (1224291322309747575770752712269362404386036022341653643490328558595726604893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af532a4a10af88bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184823713158021537961 : Int) * (1224291322309747575770752712269362404386036022341653643490328558595726604893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-226278068176431680710392015831429939276651424642889605152635869125921171907705252256476847843173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH2) = N3.frac (-226278068176431680710392015831429939276651424642889605152635869125921171907705252256476847843173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-226278068176431680710392015831429939276651424642889605152635869125921171907705252256476847843173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH2)) = N3.frac (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH2)) = q11EdgeS000G027082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 1 4 q11EdgeS000G027082F01AtanH2 q11EdgeS000G027082F01AtanH1 q11EdgeS000G027082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_df282b32614e4aed : q11EdgeS000G027082F01AtanH0 = N3.frac (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanH0_exact : hsum (-q11EdgeS000G027082F01AtanDown ^ 2) 0 6 = q11EdgeS000G027082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge8 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (-184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G027082F01AtanH0 = N3.frac (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df282b32614e4aed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G027082F01AtanH1 = N3.frac (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f34579f663b8bdea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184823713158021537961 : Int) * (2466838748420474713485539678610001262426847071897291059683680421165537862104732130024264733563902107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-455930297245158674696200388936222919204459320916077225849801896426089117641681096283049099794601847630244998620588383827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH1) = N3.frac (-455930297245158674696200388936222919204459320916077225849801896426089117641681096283049099794601847630244998620588383827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-455930297245158674696200388936222919204459320916077225849801896426089117641681096283049099794601847630244998620588383827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH1)) = N3.frac (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G027082F01AtanDown ^ 2)) * q11EdgeS000G027082F01AtanH1)) = q11EdgeS000G027082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G027082F01AtanDown ^ 2) 0 5 q11EdgeS000G027082F01AtanH1 q11EdgeS000G027082F01AtanH0 q11EdgeS000G027082F01AtanH1_exact hBridge33
theorem q11EdgeS000G027082F01AtanP0_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G027082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G027082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_845d363fdcc67b5d : q11EdgeS000G027082F01AtanP1 = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP1_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G027082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP1 = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_845d363fdcc67b5d
  have hBridge2 : q11EdgeS000G027082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP0 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184823713158021537961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (184823713158021537961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP0 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 0 q11EdgeS000G027082F01AtanP0 q11EdgeS000G027082F01AtanP1 q11EdgeS000G027082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3681d05d489e1c35 : q11EdgeS000G027082F01AtanP2 = N3.frac (34159804945518623784815744845559764037521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP2_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G027082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP2 = N3.frac (34159804945518623784815744845559764037521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3681d05d489e1c35
  have hBridge2 : q11EdgeS000G027082F01AtanP1 = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_845d363fdcc67b5d
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184823713158021537961 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34159804945518623784815744845559764037521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP1 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (34159804945518623784815744845559764037521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34159804945518623784815744845559764037521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34159804945518623784815744845559764037521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP1 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 1 q11EdgeS000G027082F01AtanP1 q11EdgeS000G027082F01AtanP2 q11EdgeS000G027082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad9da63f1c381b9b : q11EdgeS000G027082F01AtanP3 = N3.frac (6313541990784499672498385728461705872321614870622327329834681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP3_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G027082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP3 = N3.frac (6313541990784499672498385728461705872321614870622327329834681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad9da63f1c381b9b
  have hBridge2 : q11EdgeS000G027082F01AtanP2 = N3.frac (34159804945518623784815744845559764037521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3681d05d489e1c35
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34159804945518623784815744845559764037521 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6313541990784499672498385728461705872321614870622327329834681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP2 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (6313541990784499672498385728461705872321614870622327329834681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6313541990784499672498385728461705872321614870622327329834681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6313541990784499672498385728461705872321614870622327329834681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP2 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 2 q11EdgeS000G027082F01AtanP2 q11EdgeS000G027082F01AtanP3 q11EdgeS000G027082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd72ac0284ea2581 : q11EdgeS000G027082F01AtanP4 = N3.frac (1166892273915878627683555964008597985737716883182319841280289620436191811495825441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP4_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G027082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP4 = N3.frac (1166892273915878627683555964008597985737716883182319841280289620436191811495825441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd72ac0284ea2581
  have hBridge2 : q11EdgeS000G027082F01AtanP3 = N3.frac (6313541990784499672498385728461705872321614870622327329834681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad9da63f1c381b9b
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6313541990784499672498385728461705872321614870622327329834681 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1166892273915878627683555964008597985737716883182319841280289620436191811495825441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP3 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (1166892273915878627683555964008597985737716883182319841280289620436191811495825441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1166892273915878627683555964008597985737716883182319841280289620436191811495825441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1166892273915878627683555964008597985737716883182319841280289620436191811495825441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP3 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 3 q11EdgeS000G027082F01AtanP3 q11EdgeS000G027082F01AtanP4 q11EdgeS000G027082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77afb868096bfbc9 : q11EdgeS000G027082F01AtanP5 = N3.frac (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP5_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G027082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP5 = N3.frac (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77afb868096bfbc9
  have hBridge2 : q11EdgeS000G027082F01AtanP4 = N3.frac (1166892273915878627683555964008597985737716883182319841280289620436191811495825441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd72ac0284ea2581
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1166892273915878627683555964008597985737716883182319841280289620436191811495825441 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP4 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP4 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 4 q11EdgeS000G027082F01AtanP4 q11EdgeS000G027082F01AtanP5 q11EdgeS000G027082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_54ba6cb395691fc5 : q11EdgeS000G027082F01AtanP6 = N3.frac (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanP6_exact : (q11EdgeS000G027082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G027082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G027082F01AtanP6 = N3.frac (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54ba6cb395691fc5
  have hBridge2 : q11EdgeS000G027082F01AtanP5 = N3.frac (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77afb868096bfbc9
  have hBridge3 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13594988531 : Int) * (13594988531 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184823713158021537961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G027082F01AtanDown ^ 2) = (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanDown) := pow_two q11EdgeS000G027082F01AtanDown
  have hBridge10 : (q11EdgeS000G027082F01AtanDown ^ 2) = N3.frac (184823713158021537961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215669362920539849384815026996529067910418494826184374064259358647294431277686507724047369118011065801 : Int) * (184823713158021537961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G027082F01AtanP5 * (q11EdgeS000G027082F01AtanDown ^ 2)) = N3.frac (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G027082F01AtanP5 * (q11EdgeS000G027082F01AtanDown ^ 2)) = q11EdgeS000G027082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G027082F01AtanDown ^ 2) 5 q11EdgeS000G027082F01AtanP5 q11EdgeS000G027082F01AtanP6 q11EdgeS000G027082F01AtanP5_exact hBridge19
def q11EdgeS000G027082F01AtanSeries : QI := ⟨((1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Rat) / (45045 * 2 ^ 520)), ((1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F01AtanShifted : QI := ⟨((1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Rat) / (45045 * 2 ^ 520)), ((1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G027082F01AtanPositive : QI := ⟨((4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G027082F01AtanValue : QI := ⟨((1713514530395 : Rat) / 1099511627776), ((1713514530397 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_40d6a54c51c5e8a3 : q11EdgeS000G027082F01AtanSeries.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2036894a6c70b02 : q11EdgeS000G027082F01AtanSeries.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanSeries_exact : atser q11EdgeS000G027082F01AtanRatio = q11EdgeS000G027082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G027082F01AtanRatio q11EdgeS000G027082F01AtanDown q11EdgeS000G027082F01AtanUp q11EdgeS000G027082F01AtanH0 q11EdgeS000G027082F01AtanP6 q11EdgeS000G027082F01AtanSeries
    q11EdgeS000G027082F01AtanDown_exact q11EdgeS000G027082F01AtanUp_exact q11EdgeS000G027082F01AtanH0_exact q11EdgeS000G027082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01AtanDown = N3.frac (13594988531) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G027082F01AtanUp = N3.frac (3398747133) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G027082F01AtanH0 = N3.frac (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_df282b32614e4aed
  have hBridge7 : q11EdgeS000G027082F01AtanP6 = N3.frac (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54ba6cb395691fc5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13594988531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13594988531 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G027082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13594988531 : Int) * (8947039897273893104483063730601499921633226112832343394732384868516917921170713058295438100015882984077774245886949476164013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (121634904789837994921167236101269465166001107792485420377240378101765442117784206120618415379336360086375396484840252051026214609934903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) = N3.frac (121634904789837994921167236101269465166001107792485420377240378101765442117784206120618415379336360086375396484840252051026214609934903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13594988531 : Int) * (39860812469399103347535052743869510729127955517692828764709691423171998288798304989652458360845411408072103836290790371761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) = N3.frac (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat)) = N3.frac (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121634904789837994921167236101269465166001107792485420377240378101765442117784206120618415379336360086375396484840252051026214609934903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) - ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat))) = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121634904789837994921167236101269465166001107792485420377240378101765442117784206120618415379336360086375396484840252051026214609934903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (541907288357822598471422749173386078923076002894512174637175152442572384376564582106565245091648427556716812475414396685016021273091 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1911618500568429666439822587306834417805875422004880525941655021383092592202397351258018603524302794334895768398740395101023630930948136824046381370105368052379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) + ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat))) = N3.frac (1911618500568429666439822587306834417805875422004880525941655021383092592202397351258018603524302794334895768398740395101023630930948136824046381370105368052379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3398747133 : Int) * 1099511627776 - (13594988531 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G027082F01AtanUp - q11EdgeS000G027082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1911618500568429666439822587306834417805875422004880525941655021383092592202397351258018603524302794334895768398740395101023630930948136824046381370105368052379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) + ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F01AtanUp - q11EdgeS000G027082F01AtanDown)) = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G027082F01AtanSeries.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40d6a54c51c5e8a3
  have hBridge52 : q11EdgeS000G027082F01AtanSeries.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2036894a6c70b02
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) - ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat))) = q11EdgeS000G027082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanH0) + ((q11EdgeS000G027082F01AtanDown * q11EdgeS000G027082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G027082F01AtanUp - q11EdgeS000G027082F01AtanDown)) = q11EdgeS000G027082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eed92c06bc18e7ee : q11EdgeS000G027082F01AtanShifted.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0f78ccb14c226d7 : q11EdgeS000G027082F01AtanShifted.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanShifted_exact : atanS q11EdgeS000G027082F01AtanReduced = q11EdgeS000G027082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G027082F01AtanReduced q11EdgeS000G027082F01AtanRatio q11EdgeS000G027082F01AtanIndex q11EdgeS000G027082F01AtanSeries q11EdgeS000G027082F01AtanShifted
    q11EdgeS000G027082F01AtanIndex_exact q11EdgeS000G027082F01AtanRatio_exact q11EdgeS000G027082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01AtanSeries.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40d6a54c51c5e8a3
  have hBridge5 : q11EdgeS000G027082F01AtanSeries.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2036894a6c70b02
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G027082F01AtanSeries.lo) = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G027082F01AtanSeries.hi) = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G027082F01AtanShifted.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eed92c06bc18e7ee
  have hBridge17 : q11EdgeS000G027082F01AtanShifted.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f78ccb14c226d7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G027082F01AtanSeries.lo) = q11EdgeS000G027082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G027082F01AtanSeries.hi) = q11EdgeS000G027082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G027082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d65540682301c84e : q11EdgeS000G027082F01AtanPositive.lo = N3.frac (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30bb6463a728891c : q11EdgeS000G027082F01AtanPositive.hi = N3.frac (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G027082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G027082F01AtanPositive_exact : atanP q11EdgeS000G027082F01AtanMagnitude = q11EdgeS000G027082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G027082F01AtanMagnitude q11EdgeS000G027082F01AtanReduced q11EdgeS000G027082F01AtanShifted q11EdgeS000G027082F01AtanPositive
    q11EdgeS000G027082F01AtanReduced_exact q11EdgeS000G027082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01AtanMagnitude = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (1 : Int) * 15096369862500000000 < (1220937712629130753469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1205841342766630753468 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G027082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G027082F01AtanShifted.lo = N3.frac (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eed92c06bc18e7ee
  have hBridge24 : q11EdgeS000G027082F01AtanShifted.hi = N3.frac (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0f78ccb14c226d7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1911618500709048829888806457369418465021908598247326129277998646873543317448722221233154945882621982747390764239634799213387392259273590888519922181727209030299 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F01AtanShifted.hi) = N3.frac (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1911618500568429666439818831889326098095268015045228754376128084466392533233027115634212176497679064742341769901591909977420662883437682202277354209077945531749 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F01AtanShifted.lo) = N3.frac (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G027082F01AtanPositive.lo = N3.frac (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65540682301c84e
  have hBridge46 : q11EdgeS000G027082F01AtanPositive.hi = N3.frac (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30bb6463a728891c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G027082F01AtanShifted.hi) = q11EdgeS000G027082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G027082F01AtanShifted.lo) = q11EdgeS000G027082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G027082F01AtanValue_exact : atanI q11EdgeS000G027082F01AtanArgument = q11EdgeS000G027082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G027082F01AtanArgument q11EdgeS000G027082F01AtanMagnitude q11EdgeS000G027082F01AtanPositive q11EdgeS000G027082F01AtanValue
    q11EdgeS000G027082F01AtanMagnitude_exact q11EdgeS000G027082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01AtanArgument = N3.frac (1220937712629130753469) (15096369862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15096369862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15096369862499999999 rfl
  have hInt7 : (0 : Int) * 15096369862500000000 ≤ (1220937712629130753469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220937712629130753469 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G027082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G027082F01AtanPositive.lo = N3.frac (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d65540682301c84e
  have hBridge10 : q11EdgeS000G027082F01AtanPositive.hi = N3.frac (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30bb6463a728891c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713514530395 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1877932681747940221530762481940816882517292891252305124677930622068876428670350175597975848980685916319587145784562769529268896916444791959408896498245187520112748749737951232 rfl
  have hInt13 : (4595813366354234532519236546744469872640809265609121553313434481866018652595807170479279727101725555648375427832329049378006319161219917790364695088973125985559261931048343057 : Int) * 1099511627776 < ((1713514530395 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1071064916905693989164120115931167193714679928027891944167566571448930508510621130896362177195721138857646667945956098442934929505743358642334774007023650879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G027082F01AtanPositive.lo) = N3.frac (1713514530395) 1099511627776 := root129_rdn_cert (1713514530395 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713514530397 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1877932697960304728360009044014270896016973438297025128278031021788086493923737041823129616087218963326487637349359879555951243891959688005017966797398730425878453218101428223 rfl
  have hInt17 : (4595813366356916630225498174933204893344221128687022454508610126647980833012508089094553674838948445742649962856438526236304573369639890149296197771587783464843424314336405999 : Int) * 1099511627776 ≤ (1713514530397 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1071064900693329482334873553857713180214999380983171940567466171729720443257234264671208410089188091850746176381158988416252582530228462596725703707870107974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G027082F01AtanPositive.hi) = N3.frac (1713514530397) 1099511627776 := root129_rup_cert (1713514530397 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G027082F01AtanValue.lo = N3.frac (1713514530395) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G027082F01AtanValue.hi = N3.frac (1713514530397) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713514530395 : Int) * 1099511627776 = (1713514530395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G027082F01AtanPositive.lo) = q11EdgeS000G027082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713514530397 : Int) * 1099511627776 = (1713514530397 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G027082F01AtanPositive.hi) = q11EdgeS000G027082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G027082F01 : EV := ⟨⟨((1638849559869 : Rat) / 1099511627776), ((819424779937 : Rat) / 549755813888)⟩, ⟨((2995952604517 : Rat) / 2199023255552), ((2995952604519 : Rat) / 2199023255552)⟩, ⟨((1713514530395 : Rat) / 1099511627776), ((1713514530397 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G027082F01AtU_exact : edge q11EdgeS000G027082F01U q11EdgeS000G027082Y = q11EdgeS000G027082F01 := by
  refine q11Edge082_exact q11EdgeS000G027082F01U q11EdgeS000G027082Y q11EdgeS000G027082F01LogArgument q11EdgeS000G027082F01AtanArgument q11EdgeS000G027082F01LogValue q11EdgeS000G027082F01AtanValue q11EdgeS000G027082F01
    q11EdgeS000G027082F01LogArgument_exact q11EdgeS000G027082F01AtanArgument_exact q11EdgeS000G027082F01LogValue_exact q11EdgeS000G027082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G027082F01U = N3.frac (1220937712629130753469) (312639066994466405000) := rfl
  have hBridge5 : q11EdgeS000G027082Y = N3.frac (3019273972500000) (62527813398893281) := rfl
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
  have hInt17 : 0 < (312639066994466405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312639066994466404999 rfl
  have hInt18 : (0 : Int) * 312639066994466405000 ≤ (1220937712629130753469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1220937712629130753469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G027082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62527813398893281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62527813398893280 rfl
  have hInt22 : (0 : Int) * 62527813398893281 ≤ (3019273972500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3019273972500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G027082F01LogValue.lo = N3.frac (2995952604517) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G027082F01LogValue.hi = N3.frac (2995952604519) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2995952604517 : Int) * (2199023255552 : Int) = (2995952604517 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) = N3.frac (2995952604517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2995952604519 : Int) * (2199023255552 : Int) = (2995952604519 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) = N3.frac (2995952604519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G027082F01AtanValue.lo = N3.frac (1713514530395) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G027082F01AtanValue.hi = N3.frac (1713514530397) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2995952604517 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796929348965 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) - (1 : Rat)) = N3.frac (796929348965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137500115782982269178438746112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1220937712629130753469 : Int) * (796929348965 : Int) * (137500115782982269178438746112000 : Int) = (194600219290469885971182017061917 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) - (1 : Rat))) = N3.frac (194600219290469885971182017061917) (137500115782982269178438746112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3019273972500000 : Int) * (1713514530395 : Int) * (2148439309109097955913105408 : Int) = (161674056972568238879296875 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.lo) = N3.frac (161674056972568238879296875) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137500115782982269178438746112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1361387284980022467113254912000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((194600219290469885971182017061917 : Int) * 2148439309109097955913105408 + (161674056972568238879296875 : Int) * 137500115782982269178438746112000) * (1361387284980022467113254912000 : Int) = (2029181771650636170885713040217 : Int) * 137500115782982269178438746112000 * 2148439309109097955913105408 := rfl
  have hBridge57 : ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.lo)) = N3.frac (2029181771650636170885713040217) (1361387284980022467113254912000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2995952604519 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796929348967 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) - (1 : Rat)) = N3.frac (796929348967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312639066994466405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1220937712629130753469 : Int) * (796929348967 : Int) * (687500578914911345892193730560000 : Int) = (973001096454791305281168346816523 : Int) * 312639066994466405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) - (1 : Rat))) = N3.frac (973001096454791305281168346816523) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62527813398893281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3019273972500000 : Int) * (1713514530397 : Int) * (2148439309109097955913105408 : Int) = (161674056972756943502578125 : Int) * 62527813398893281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.hi) = N3.frac (161674056972756943502578125) (2148439309109097955913105408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148439309109097955913105408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687500578914911345892193730560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((973001096454791305281168346816523 : Int) * 2148439309109097955913105408 + (161674056972756943502578125 : Int) * 687500578914911345892193730560000) * (687500578914911345892193730560000 : Int) = (1024736794686073527201993346816523 : Int) * 687500578914911345892193730560000 * 2148439309109097955913105408 := rfl
  have hBridge77 : ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.hi)) = N3.frac (1024736794686073527201993346816523) (687500578914911345892193730560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1361387284980022467113254912000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1638849559869 : Int) * 1361387284980022467113254912000 ≤ (2029181771650636170885713040217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215811950204705004221095739392 rfl
  have hInt80 : (2029181771650636170885713040217 : Int) * 1099511627776 < ((1638849559869 : Int)+1) * 1361387284980022467113254912000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145575334775317462892159172607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.lo))) = N3.frac (1638849559869) 1099511627776 := root129_rdn_cert (1638849559869 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687500578914911345892193730560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1638849559874 : Int)-1) * 687500578914911345892193730560000 < (1024736794686073527201993346816523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110247679649757675451361523662847 rfl
  have hInt84 : (1024736794686073527201993346816523 : Int) * 1099511627776 ≤ (1638849559874 : Int) * 687500578914911345892193730560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577252899265153670440832206897152 rfl
  have hBridge85 : (rup ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.hi))) = N3.frac (1638849559874) 1099511627776 := root129_rup_cert (1638849559874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G027082F01.g.lo = N3.frac (1638849559869) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1638849559869 : Int) * 1099511627776 = (1638849559869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.lo))) = q11EdgeS000G027082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G027082F01.g.hi = N3.frac (819424779937) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1638849559874 : Int) * 549755813888 = (819424779937 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G027082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G027082Y * q11EdgeS000G027082F01AtanValue.hi))) = q11EdgeS000G027082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G027082F01.l.lo = N3.frac (2995952604517) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2995952604517 : Int) * 2199023255552 = (2995952604517 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.lo) = q11EdgeS000G027082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G027082F01.l.hi = N3.frac (2995952604519) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2995952604519 : Int) * 2199023255552 = (2995952604519 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G027082F01LogValue.hi) = q11EdgeS000G027082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G027082F01.a.lo = N3.frac (1713514530395) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713514530395 : Int) * 1099511627776 = (1713514530395 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G027082F01AtanValue.lo = q11EdgeS000G027082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G027082F01.a.hi = N3.frac (1713514530397) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713514530397 : Int) * 1099511627776 = (1713514530397 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G027082F01AtanValue.hi = q11EdgeS000G027082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G027082F01_exact : edge (q11EdgeS000G027082X + frequencyEdge 1) q11EdgeS000G027082Y = q11EdgeS000G027082F01 := by
  rw [q11EdgeS000G027082F01U_exact]
  exact q11EdgeS000G027082F01AtU_exact

end Li2Lean.P0.Q11Data
end
