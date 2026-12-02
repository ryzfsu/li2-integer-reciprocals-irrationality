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
def q11EdgeS004G020082E2U : Rat := ((402878587044289173289 : Rat) / 5757660409708729805000)
def q11EdgeS004G020082E2LogArgument : Rat := ((20028545928666552740112602456156623071077521 : Rat) / 33150653393527298359355878426495338025000000)
def q11EdgeS004G020082E2AtanArgument : Rat := ((402878587044289173289 : Rat) / 4457155457550000000000)
theorem q11EdgeS004G020082E2U_exact : q11EdgeS004G020082X - 2 = q11EdgeS004G020082E2U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 1 - (2 : Int) * 5757660409708729805000) * (5757660409708729805000 : Int) = (402878587044289173289 : Int) * 5757660409708729805000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082X - (2 : Rat)) = N3.frac (402878587044289173289) (5757660409708729805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082E2U = N3.frac (402878587044289173289) (5757660409708729805000) := rfl
  have hInt9 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (402878587044289173289 : Int) * 5757660409708729805000 = (402878587044289173289 : Int) * 5757660409708729805000 := rfl
  have hBridge12 : (q11EdgeS004G020082X - (2 : Rat)) = q11EdgeS004G020082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082E2LogArgument_exact : q11EdgeS004G020082E2U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082E2LogArgument := by
  have hBridge1 : q11EdgeS004G020082E2U = N3.frac (402878587044289173289) (5757660409708729805000) := rfl
  have hInt2 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (402878587044289173289 : Int) * (402878587044289173289 : Int) * (33150653393527298359355878426495338025000000 : Int) = (162311155898802888110102456156623071077521 : Int) * 5757660409708729805000 * 5757660409708729805000 := rfl
  have hBridge6 : (q11EdgeS004G020082E2U * q11EdgeS004G020082E2U) = N3.frac (162311155898802888110102456156623071077521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2U ^ 2) = (q11EdgeS004G020082E2U * q11EdgeS004G020082E2U) := pow_two q11EdgeS004G020082E2U
  have hBridge8 : (q11EdgeS004G020082E2U ^ 2) = N3.frac (162311155898802888110102456156623071077521) (33150653393527298359355878426495338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((162311155898802888110102456156623071077521 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 33150653393527298359355878426495338025000000) * (33150653393527298359355878426495338025000000 : Int) = (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082E2U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082E2LogArgument = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := rfl
  have hInt23 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 = (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 := rfl
  have hBridge26 : ((q11EdgeS004G020082E2U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082E2AtanArgument_exact : q11EdgeS004G020082E2U / q11EdgeS004G020082Y = q11EdgeS004G020082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G020082E2U = N3.frac (402878587044289173289) (5757660409708729805000) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (402878587044289173289 : Int) * 1151532081941745961 * (4457155457550000000000 : Int) = (402878587044289173289 : Int) * 5757660409708729805000 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082E2U / q11EdgeS004G020082Y) = N3.frac (402878587044289173289) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082E2AtanArgument = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt10 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (402878587044289173289 : Int) * 4457155457550000000000 = (402878587044289173289 : Int) * 4457155457550000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082E2U / q11EdgeS004G020082Y) = q11EdgeS004G020082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082E2LogK : Int := -1
def q11EdgeS004G020082E2LogDown : Rat := ((1328578286201 : Rat) / 1099511627776)
def q11EdgeS004G020082E2LogUp : Rat := ((664289143101 : Rat) / 549755813888)
def q11EdgeS004G020082E2LogY : Rat := ((229066658425 : Rat) / 2428089913977)
theorem q11EdgeS004G020082E2LogK_exact : logRed q11EdgeS004G020082E2LogArgument = q11EdgeS004G020082E2LogK := by
  have hBridge1 : q11EdgeS004G020082E2LogArgument = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := rfl
  have hInt2 : (33150653393527298359355878426495338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7339210910773239320186623394968918778775119 : Int) * 20028545928666552740112602456156623071077521 + (4434112385709211733796894946244374532572395 : Int) * 33150653393527298359355878426495338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082E2LogArgument.num = (20028545928666552740112602456156623071077521 : Int) ∧ q11EdgeS004G020082E2LogArgument.den = (33150653393527298359355878426495338025000000 : Nat) := N3.canonical hInt2 (-7339210910773239320186623394968918778775119) (4434112385709211733796894946244374532572395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 20028545928666552740112602456156623071077521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (20028545928666552740112602456156623071077521 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 20028545928666552740112602456156623071077521 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33150653393527298359355878426495338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33150653393527298359355878426495338025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33150653393527298359355878426495338025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20028545928666552740112602456156623071077521 : Int) * 2 * (16575326696763649179677939213247669012500000 : Int) = (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G020082E2LogArgument / pow2z (-1 : Int)) = N3.frac (20028545928666552740112602456156623071077521) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (16575326696763649179677939213247669012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16575326696763649179677939213247669012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (20028545928666552740112602456156623071077521 : Int) * 3 ≤ (4 : Int) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6215669001054938498373949484520806836767437 rfl
  have hBridge43 : (q11EdgeS004G020082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (16575326696763649179677939213247669012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16575326696763649179677939213247669012499999 rfl
  have hInt46 : (2 : Int) * 16575326696763649179677939213247669012500000 ≤ (20028545928666552740112602456156623071077521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26934984392472359860981928941974531188232563 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 20028545928666552740112602456156623071077521 : Int) - (Nat.log2 33150653393527298359355878426495338025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G020082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G020082E2LogDown_exact : rdn (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK) = q11EdgeS004G020082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G020082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G020082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G020082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G020082E2LogArgument = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := rfl
  have hInt11 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20028545928666552740112602456156623071077521 : Int) * 2 * (16575326696763649179677939213247669012500000 : Int) = (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK) = N3.frac (20028545928666552740112602456156623071077521) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (16575326696763649179677939213247669012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1328578286201 : Int) * 16575326696763649179677939213247669012500000 ≤ (20028545928666552740112602456156623071077521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6607544116444619036301933698377214480323296 rfl
  have hInt19 : (20028545928666552740112602456156623071077521 : Int) * 1099511627776 < ((1328578286201 : Int)+1) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9967782580319030143376005514870454532176703 rfl
  have hBridge20 : (rdn (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK)) = N3.frac (1328578286201) 1099511627776 := root129_rdn_cert (1328578286201 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G020082E2LogDown = N3.frac (1328578286201) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1328578286201 : Int) * 1099511627776 = (1328578286201 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK)) = q11EdgeS004G020082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G020082E2LogUp_exact : rup (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK) = q11EdgeS004G020082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G020082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G020082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G020082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G020082E2LogArgument = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := rfl
  have hInt18 : (33150653393527298359355878426495338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20028545928666552740112602456156623071077521 : Int) * 2 * (16575326696763649179677939213247669012500000 : Int) = (20028545928666552740112602456156623071077521 : Int) * 33150653393527298359355878426495338025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK) = N3.frac (20028545928666552740112602456156623071077521) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (16575326696763649179677939213247669012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1328578286202 : Int)-1) * 16575326696763649179677939213247669012500000 < (20028545928666552740112602456156623071077521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6607544116444619036301933698377214480323295 rfl
  have hInt26 : (20028545928666552740112602456156623071077521 : Int) * 1099511627776 ≤ (1328578286202 : Int) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9967782580319030143376005514870454532176704 rfl
  have hBridge27 : (rup (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK)) = N3.frac (1328578286202) 1099511627776 := root129_rup_cert (1328578286202 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G020082E2LogUp = N3.frac (664289143101) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1328578286202 : Int) * 549755813888 = (664289143101 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G020082E2LogArgument / pow2z q11EdgeS004G020082E2LogK)) = q11EdgeS004G020082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G020082E2LogY_exact : logCoordinate q11EdgeS004G020082E2LogDown = q11EdgeS004G020082E2LogY := by
  have hBridge1 : q11EdgeS004G020082E2LogDown = N3.frac (1328578286201) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1328578286201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (229066658425 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082E2LogDown - (1 : Rat)) = N3.frac (229066658425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1328578286201 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2428089913977 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082E2LogDown + (1 : Rat)) = N3.frac (2428089913977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229066658425 : Int) * 1099511627776 * (2428089913977 : Int) = (229066658425 : Int) * 1099511627776 * (2428089913977 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082E2LogDown - (1 : Rat)) / (q11EdgeS004G020082E2LogDown + (1 : Rat))) = N3.frac (229066658425) (2428089913977) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082E2LogDown = ((q11EdgeS004G020082E2LogDown - (1 : Rat)) / (q11EdgeS004G020082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082E2LogDown = N3.frac (229066658425) (2428089913977) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt23 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229066658425 : Int) * 2428089913977 = (229066658425 : Int) * 2428089913977 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082E2LogDown = q11EdgeS004G020082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082E2LogH0 : Rat := ((793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836 : Rat) / 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961)
def q11EdgeS004G020082E2LogH1 : Rat := ((44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603 : Rat) / 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809)
def q11EdgeS004G020082E2LogH2 : Rat := ((22914868496809063433291393656895927153849800672423202832764490825256553696 : Rat) / 113845556561289918388340695631455523411564241827756445121415297373678346605)
def q11EdgeS004G020082E2LogH3 : Rat := ((555566698490409088784980747885573087592053977307 : Rat) / 3862038068565458615594397994881642625425218858649)
def q11EdgeS004G020082E2LogH4 : Rat := ((73315455375918236218684 : Rat) / 655068958928537251106281)
def q11EdgeS004G020082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082E2LogP1 : Rat := ((52471534001995623480625 : Rat) / 5895620630356835259956529)
def q11EdgeS004G020082E2LogP2 : Rat := ((2753261880522582850633608570576421839750390625 : Rat) / 34758342617089127540349581953934783628826969727841)
def q11EdgeS004G020082E2LogP3 : Rat := ((144467874380239117871918923335988494585022723107369690520265869140625 : Rat) / 204922001810321853099013252136619942140815635289961601218547535272621023889)
def q11EdgeS004G020082E2LogP4 : Rat := ((7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625 : Rat) / 1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281)
def q11EdgeS004G020082E2LogP5 : Rat := ((397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625 : Rat) / 7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649)
def q11EdgeS004G020082E2LogP6 : Rat := ((20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625 : Rat) / 41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321)
theorem q11EdgeS004G020082E2LogH6_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 6 0 = q11EdgeS004G020082E2LogH6 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082E2LogH5_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 5 1 = q11EdgeS004G020082E2LogH5 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5895620630356835259956529 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH6)) = q11EdgeS004G020082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 5 0 q11EdgeS004G020082E2LogH6 q11EdgeS004G020082E2LogH5 q11EdgeS004G020082E2LogH6_exact hBridge32
theorem q11EdgeS004G020082E2LogH4_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 4 2 = q11EdgeS004G020082E2LogH4 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH4 = N3.frac (73315455375918236218684) (655068958928537251106281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (1 : Int) * (5895620630356835259956529 : Int) = (4770139454726874861875 : Int) * 5895620630356835259956529 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH5) = N3.frac (4770139454726874861875) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (655068958928537251106281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5895620630356835259956529 + (4770139454726874861875 : Int) * 9) * (655068958928537251106281 : Int) = (73315455375918236218684 : Int) * 9 * 5895620630356835259956529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH5)) = N3.frac (73315455375918236218684) (655068958928537251106281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (655068958928537251106281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (655068958928537251106281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73315455375918236218684 : Int) * 655068958928537251106281 = (73315455375918236218684 : Int) * 655068958928537251106281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH5)) = q11EdgeS004G020082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 4 1 q11EdgeS004G020082E2LogH5 q11EdgeS004G020082E2LogH4 q11EdgeS004G020082E2LogH5_exact hBridge32
theorem q11EdgeS004G020082E2LogH3_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 3 3 = q11EdgeS004G020082E2LogH3 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH3 = N3.frac (555566698490409088784980747885573087592053977307) (3862038068565458615594397994881642625425218858649) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH4 = N3.frac (73315455375918236218684) (655068958928537251106281) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (655068958928537251106281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (73315455375918236218684 : Int) * (3862038068565458615594397994881642625425218858649 : Int) = (3846974409629286557209605759624141102736997500 : Int) * 5895620630356835259956529 * 655068958928537251106281 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH4) = N3.frac (3846974409629286557209605759624141102736997500) (3862038068565458615594397994881642625425218858649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3862038068565458615594397994881642625425218858649 + (3846974409629286557209605759624141102736997500 : Int) * 7) * (3862038068565458615594397994881642625425218858649 : Int) = (555566698490409088784980747885573087592053977307 : Int) * 7 * 3862038068565458615594397994881642625425218858649 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH4)) = N3.frac (555566698490409088784980747885573087592053977307) (3862038068565458615594397994881642625425218858649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (555566698490409088784980747885573087592053977307 : Int) * 3862038068565458615594397994881642625425218858649 = (555566698490409088784980747885573087592053977307 : Int) * 3862038068565458615594397994881642625425218858649 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH4)) = q11EdgeS004G020082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 3 2 q11EdgeS004G020082E2LogH4 q11EdgeS004G020082E2LogH3 q11EdgeS004G020082E2LogH4_exact hBridge32
theorem q11EdgeS004G020082E2LogH2_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 2 4 = q11EdgeS004G020082E2LogH2 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH2 = N3.frac (22914868496809063433291393656895927153849800672423202832764490825256553696) (113845556561289918388340695631455523411564241827756445121415297373678346605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH3 = N3.frac (555566698490409088784980747885573087592053977307) (3862038068565458615594397994881642625425218858649) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3862038068565458615594397994881642625425218858649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22769111312257983677668139126291104682312848365551289024283059474735669321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (555566698490409088784980747885573087592053977307 : Int) * (22769111312257983677668139126291104682312848365551289024283059474735669321 : Int) = (29151436910215951124650906120964494307390461374382761696286270104176875 : Int) * 5895620630356835259956529 * 3862038068565458615594397994881642625425218858649 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH3) = N3.frac (29151436910215951124650906120964494307390461374382761696286270104176875) (22769111312257983677668139126291104682312848365551289024283059474735669321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22769111312257983677668139126291104682312848365551289024283059474735669321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113845556561289918388340695631455523411564241827756445121415297373678346605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22769111312257983677668139126291104682312848365551289024283059474735669321 + (29151436910215951124650906120964494307390461374382761696286270104176875 : Int) * 5) * (113845556561289918388340695631455523411564241827756445121415297373678346605 : Int) = (22914868496809063433291393656895927153849800672423202832764490825256553696 : Int) * 5 * 22769111312257983677668139126291104682312848365551289024283059474735669321 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH3)) = N3.frac (22914868496809063433291393656895927153849800672423202832764490825256553696) (113845556561289918388340695631455523411564241827756445121415297373678346605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113845556561289918388340695631455523411564241827756445121415297373678346605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113845556561289918388340695631455523411564241827756445121415297373678346605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22914868496809063433291393656895927153849800672423202832764490825256553696 : Int) * 113845556561289918388340695631455523411564241827756445121415297373678346605 = (22914868496809063433291393656895927153849800672423202832764490825256553696 : Int) * 113845556561289918388340695631455523411564241827756445121415297373678346605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH3)) = q11EdgeS004G020082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 2 3 q11EdgeS004G020082E2LogH3 q11EdgeS004G020082E2LogH2 q11EdgeS004G020082E2LogH3_exact hBridge32
theorem q11EdgeS004G020082E2LogH1_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 1 5 = q11EdgeS004G020082E2LogH1 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH1 = N3.frac (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603) (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH2 = N3.frac (22914868496809063433291393656895927153849800672423202832764490825256553696) (113845556561289918388340695631455523411564241827756445121415297373678346605) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113845556561289918388340695631455523411564241827756445121415297373678346605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (22914868496809063433291393656895927153849800672423202832764490825256553696 : Int) * (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) = (240475660296315022615154471809998071924836948811285827782932390364053829790818805269080745628000 : Int) * 5895620630356835259956529 * 113845556561289918388340695631455523411564241827756445121415297373678346605 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH2) = N3.frac (240475660296315022615154471809998071924836948811285827782932390364053829790818805269080745628000) (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 + (240475660296315022615154471809998071924836948811285827782932390364053829790818805269080745628000 : Int) * 3) * (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) = (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603 : Int) * 3 * 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH2)) = N3.frac (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603) (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603 : Int) * 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 = (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603 : Int) * 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH2)) = q11EdgeS004G020082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 1 4 q11EdgeS004G020082E2LogH2 q11EdgeS004G020082E2LogH1 q11EdgeS004G020082E2LogH2_exact hBridge32
theorem q11EdgeS004G020082E2LogH0_exact : hsum (q11EdgeS004G020082E2LogY ^ 2) 0 6 = q11EdgeS004G020082E2LogH0 := by
  have hBridge1 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt2 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge6 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge8 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082E2LogH0 = N3.frac (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836) (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082E2LogH1 = N3.frac (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603) (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809) := rfl
  have hInt19 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52471534001995623480625 : Int) * (44986489789442769091399245832314435392234027761160380138073940333625683030402101920271355471943603 : Int) * (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) = (2360510128617175194768213437498061527093794482283552523443161208729802605295165583876007758199622729548408732552563191875 : Int) * 5895620630356835259956529 * 134238042387439362206352274081513311960927572437047282930873023829784887601833849345006824178946809 := rfl
  have hBridge23 : ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH1) = N3.frac (2360510128617175194768213437498061527093794482283552523443161208729802605295165583876007758199622729548408732552563191875) (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 + (2360510128617175194768213437498061527093794482283552523443161208729802605295165583876007758199622729548408732552563191875 : Int) * 1) * (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) = (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836 : Int) * 1 * 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH1)) = N3.frac (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836) (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836 : Int) * 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 = (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836 : Int) * 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082E2LogY ^ 2) * q11EdgeS004G020082E2LogH1)) = q11EdgeS004G020082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 0 5 q11EdgeS004G020082E2LogH1 q11EdgeS004G020082E2LogH0 q11EdgeS004G020082E2LogH1_exact hBridge32
theorem q11EdgeS004G020082E2LogP0_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082E2LogP0 := by
  have hBridge1 : q11EdgeS004G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082E2LogP1_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082E2LogP1 := by
  have hBridge1 : q11EdgeS004G020082E2LogP1 = N3.frac (52471534001995623480625) (5895620630356835259956529) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52471534001995623480625 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 1 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP0 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52471534001995623480625 : Int) * 5895620630356835259956529 = (52471534001995623480625 : Int) * 5895620630356835259956529 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP0 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 0 q11EdgeS004G020082E2LogP0 q11EdgeS004G020082E2LogP1 q11EdgeS004G020082E2LogP0_exact hBridge19
theorem q11EdgeS004G020082E2LogP2_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082E2LogP2 := by
  have hBridge1 : q11EdgeS004G020082E2LogP2 = N3.frac (2753261880522582850633608570576421839750390625) (34758342617089127540349581953934783628826969727841) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP1 = N3.frac (52471534001995623480625) (5895620630356835259956529) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34758342617089127540349581953934783628826969727841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52471534001995623480625 : Int) * (52471534001995623480625 : Int) * (34758342617089127540349581953934783628826969727841 : Int) = (2753261880522582850633608570576421839750390625 : Int) * 5895620630356835259956529 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP1 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (2753261880522582850633608570576421839750390625) (34758342617089127540349581953934783628826969727841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34758342617089127540349581953934783628826969727841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34758342617089127540349581953934783628826969727841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2753261880522582850633608570576421839750390625 : Int) * 34758342617089127540349581953934783628826969727841 = (2753261880522582850633608570576421839750390625 : Int) * 34758342617089127540349581953934783628826969727841 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP1 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 1 q11EdgeS004G020082E2LogP1 q11EdgeS004G020082E2LogP2 q11EdgeS004G020082E2LogP1_exact hBridge19
theorem q11EdgeS004G020082E2LogP3_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082E2LogP3 := by
  have hBridge1 : q11EdgeS004G020082E2LogP3 = N3.frac (144467874380239117871918923335988494585022723107369690520265869140625) (204922001810321853099013252136619942140815635289961601218547535272621023889) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP2 = N3.frac (2753261880522582850633608570576421839750390625) (34758342617089127540349581953934783628826969727841) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (34758342617089127540349581953934783628826969727841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (204922001810321853099013252136619942140815635289961601218547535272621023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2753261880522582850633608570576421839750390625 : Int) * (52471534001995623480625 : Int) * (204922001810321853099013252136619942140815635289961601218547535272621023889 : Int) = (144467874380239117871918923335988494585022723107369690520265869140625 : Int) * 34758342617089127540349581953934783628826969727841 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP2 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (144467874380239117871918923335988494585022723107369690520265869140625) (204922001810321853099013252136619942140815635289961601218547535272621023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (204922001810321853099013252136619942140815635289961601218547535272621023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (204922001810321853099013252136619942140815635289961601218547535272621023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144467874380239117871918923335988494585022723107369690520265869140625 : Int) * 204922001810321853099013252136619942140815635289961601218547535272621023889 = (144467874380239117871918923335988494585022723107369690520265869140625 : Int) * 204922001810321853099013252136619942140815635289961601218547535272621023889 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP2 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 2 q11EdgeS004G020082E2LogP2 q11EdgeS004G020082E2LogP3 q11EdgeS004G020082E2LogP2_exact hBridge19
theorem q11EdgeS004G020082E2LogP4_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082E2LogP4 := by
  have hBridge1 : q11EdgeS004G020082E2LogP4 = N3.frac (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625) (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP3 = N3.frac (144467874380239117871918923335988494585022723107369690520265869140625) (204922001810321853099013252136619942140815635289961601218547535272621023889) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (204922001810321853099013252136619942140815635289961601218547535272621023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144467874380239117871918923335988494585022723107369690520265869140625 : Int) * (52471534001995623480625 : Int) * (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 : Int) = (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625 : Int) * 204922001810321853099013252136619942140815635289961601218547535272621023889 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP3 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625) (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625 : Int) * 1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 = (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625 : Int) * 1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP3 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 3 q11EdgeS004G020082E2LogP3 q11EdgeS004G020082E2LogP4 q11EdgeS004G020082E2LogP3_exact hBridge19
theorem q11EdgeS004G020082E2LogP5_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082E2LogP5 := by
  have hBridge1 : q11EdgeS004G020082E2LogP5 = N3.frac (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625) (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP4 = N3.frac (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625) (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7580450982738749283855589484195052201962403602189651378385852959036537509624804840087890625 : Int) * (52471534001995623480625 : Int) * (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 : Int) = (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625 : Int) * 1208142381486954259857170466733619807648348151933425546377857214468063988416504644105061417610521281 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP4 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625) (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625 : Int) * 7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 = (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625 : Int) * 7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP4 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 4 q11EdgeS004G020082E2LogP4 q11EdgeS004G020082E2LogP5 q11EdgeS004G020082E2LogP4_exact hBridge19
theorem q11EdgeS004G020082E2LogP6_exact : (q11EdgeS004G020082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082E2LogP6 := by
  have hBridge1 : q11EdgeS004G020082E2LogP6 = N3.frac (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625) (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321) := rfl
  have hBridge2 : q11EdgeS004G020082E2LogP5 = N3.frac (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625) (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649) := rfl
  have hBridge3 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hInt4 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge8 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge10 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge9.trans hBridge8
  have hInt11 : (7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (397757891491237422140184519350890261853355605835700549081112898614175989954925224941542138390781292819976806640625 : Int) * (52471534001995623480625 : Int) * (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 : Int) = (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625 : Int) * 7122749148702925411042712409560079250279194667405049152501718833831939321709421356309707194411617754202754845156221089393649 * 5895620630356835259956529 := rfl
  have hBridge15 : (q11EdgeS004G020082E2LogP5 * (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625) (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625 : Int) * 41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 = (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625 : Int) * 41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 := rfl
  have hBridge19 : (q11EdgeS004G020082E2LogP5 * (q11EdgeS004G020082E2LogY ^ 2)) = q11EdgeS004G020082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2LogY ^ 2) 5 q11EdgeS004G020082E2LogP5 q11EdgeS004G020082E2LogP6 q11EdgeS004G020082E2LogP5_exact hBridge19
def q11EdgeS004G020082E2LogPositive : QI := ⟨((-554048169055 : Rat) / 1099511627776), ((-554048169053 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082E2LogPositive_exact : logPos q11EdgeS004G020082E2LogArgument q11EdgeS004G020082E2LogK = q11EdgeS004G020082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082E2LogArgument q11EdgeS004G020082E2LogK q11EdgeS004G020082E2LogDown q11EdgeS004G020082E2LogUp q11EdgeS004G020082E2LogY q11EdgeS004G020082E2LogH0 q11EdgeS004G020082E2LogP6 q11EdgeS004G020082E2LogPositive
    q11EdgeS004G020082E2LogDown_exact q11EdgeS004G020082E2LogUp_exact q11EdgeS004G020082E2LogY_exact q11EdgeS004G020082E2LogH0_exact q11EdgeS004G020082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2LogDown = N3.frac (1328578286201) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082E2LogUp = N3.frac (664289143101) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082E2LogY = N3.frac (229066658425) (2428089913977) := rfl
  have hBridge7 : q11EdgeS004G020082E2LogH0 = N3.frac (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836) (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961) := rfl
  have hBridge8 : q11EdgeS004G020082E2LogP6 = N3.frac (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625) (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1328578286201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1328578286200 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2428089913977 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2428089913976 rfl
  have hInt15 : (0 : Int) * 2428089913977 ≤ (229066658425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229066658425 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G020082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (229066658425 : Int) * (793777082206719998643958481166395756002559868638400125023634142745611949461897538507176807137268262085410058194354906457836 : Int) * (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) = (181827863755439875168992100595224572228608024855005271277266097228476784094986846005571754091594731078712003976465667620799945676668300 : Int) * 2428089913977 * 791416572078102823449190267728897694475466074156116572500190981536882146856602372923300799379068639355861649461802343265961 := rfl
  have hBridge21 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0) = N3.frac (181827863755439875168992100595224572228608024855005271277266097228476784094986846005571754091594731078712003976465667620799945676668300) (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (181827863755439875168992100595224572228608024855005271277266097228476784094986846005571754091594731078712003976465667620799945676668300 : Int) * (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) = (363655727510879750337984201190449144457216049710010542554532194456953568189973692011143508183189462157424007952931335241599891353336600 : Int) * 1 * 1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) = N3.frac (363655727510879750337984201190449144457216049710010542554532194456953568189973692011143508183189462157424007952931335241599891353336600) (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (101962844893453703103648145552715054581391057564905441564264520744701864099559607105366479254269993501973178912811139808078147577141482006859907361041435738654617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229066658425 : Int) * (20870966727944550085764849069453543772294017975750770952381980509114762507084522036017929241264037277137885288845519905149936676025390625 : Int) * (101962844893453703103648145552715054581391057564905441564264520744701864099559607105366479254269993501973178912811139808078147577141482006859907361041435738654617 : Int) = (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 2428089913977 * 41993026825949552838777199116526180735608112954677191646298357035458089016787186058362987184506851094813631554828761309964903172556349896286708684321 := rfl
  have hBridge31 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) = N3.frac (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625) (101962844893453703103648145552715054581391057564905441564264520744701864099559607105366479254269993501973178912811139808078147577141482006859907361041435738654617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2428089913977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229066658425 : Int) * (229066658425 : Int) * (5895620630356835259956529 : Int) = (52471534001995623480625 : Int) * 2428089913977 * 2428089913977 := rfl
  have hBridge36 : (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) = N3.frac (52471534001995623480625) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G020082E2LogY ^ 2) = (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogY) := pow_two q11EdgeS004G020082E2LogY
  have hBridge38 : (q11EdgeS004G020082E2LogY ^ 2) = N3.frac (52471534001995623480625) (5895620630356835259956529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5895620630356835259956529 - (52471534001995623480625 : Int) * 1) * (5895620630356835259956529 : Int) = (5843149096354839636475904 : Int) * 1 * 5895620630356835259956529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2)) = N3.frac (5843149096354839636475904) (5895620630356835259956529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (101962844893453703103648145552715054581391057564905441564264520744701864099559607105366479254269993501973178912811139808078147577141482006859907361041435738654617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5895620630356835259956529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (101055366746841131526616684801444836193915134881983056579039020516353709555132920447381158374664475026284557668454082990633180435946074809384844301256268282068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5843149096354839636475904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 5895620630356835259956529 * (101055366746841131526616684801444836193915134881983056579039020516353709555132920447381158374664475026284557668454082990633180435946074809384844301256268282068992 : Int) = (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 101962844893453703103648145552715054581391057564905441564264520744701864099559607105366479254269993501973178912811139808078147577141482006859907361041435738654617 * (5843149096354839636475904 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))) = N3.frac (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625) (101055366746841131526616684801444836193915134881983056579039020516353709555132920447381158374664475026284557668454082990633180435946074809384844301256268282068992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (101055366746841131526616684801444836193915134881983056579039020516353709555132920447381158374664475026284557668454082990633180435946074809384844301256268282068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) = (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 1 * 101055366746841131526616684801444836193915134881983056579039020516353709555132920447381158374664475026284557668454082990633180435946074809384844301256268282068992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2)))) = N3.frac (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625) (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G020082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G020082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G020082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G020082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((664289143101 : Int) * 1099511627776 - (1328578286201 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1328578286201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1328578286201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1328578286201 : Int) = (1 : Int) * 1099511627776 * (1328578286201 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) / q11EdgeS004G020082E2LogDown) = N3.frac (1) (1328578286201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((363655727510879750337984201190449144457216049710010542554532194456953568189973692011143508183189462157424007952931335241599891353336600 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 - (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897) * (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) = (9562025860147783800163506118237986573405114962621854993989619810853845413643743908165025561973207378760375355124954511922643139675854852513975087467507483523175 : Int) * 1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) = N3.frac (9562025860147783800163506118237986573405114962621854993989619810853845413643743908165025561973207378760375355124954511922643139675854852513975087467507483523175) (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G020082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9562025860147783800163506118237986573405114962621854993989619810853845413643743908165025561973207378760375355124954511922643139675854852513975087467507483523175 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) * (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Int) = (-12140796380216745192233529863680598559472652834315923246833637258708103120211906085709939827588193718675035895278895828050578907053716110255584997158863511681535606278825050989 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogK : Rat) * L2.hi)) = N3.frac (-12140796380216745192233529863680598559472652834315923246833637258708103120211906085709939827588193718675035895278895828050578907053716110255584997158863511681535606278825050989) (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((363655727510879750337984201190449144457216049710010542554532194456953568189973692011143508183189462157424007952931335241599891353336600 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 + (4780842606469614156836201136664194012693859794322111782679695069406398902335326851828904544684448642198611031086809170704518942977488040924072265625 : Int) * 1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897) * (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) = (9562025860157345485376445346551658975678443350647242713578264034419204803782556705969696215676865187849744252409351733984816758017263890399930063549355628054425 : Int) * 1921630596417092904714105215600164802135968048134706991390372804175959367213834736625831511983218107547952549132420980008024269722236897 * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) = N3.frac (9562025860157345485376445346551658975678443350647242713578264034419204803782556705969696215676865187849744252409351733984816758017263890399930063549355628054425) (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1328578286201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9562025860157345485376445346551658975678443350647242713578264034419204803782556705969696215676865187849744252409351733984816758017263890399930063549355628054425 : Int) * 1328578286201 + (1 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) * (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) = (9562025860195376878707358370147315441689656985993909539003342144102444659331306539904787146105286552378367553454999709691723500566741576930122250065434058573721 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 * 1328578286201 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) / q11EdgeS004G020082E2LogDown)) = N3.frac (9562025860195376878707358370147315441689656985993909539003342144102444659331306539904787146105286552378367553454999709691723500566741576930122250065434058573721) (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G020082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9562025860195376878707358370147315441689656985993909539003342144102444659331306539904787146105286552378367553454999709691723500566741576930122250065434058573721 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496) * (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Int) = (-12140796380194051043886447756478664968560858951100602200428474494783699560538080754022995610426230430443337488335871462014057644062233487197521607945349368474348706068144979091 : Int) * 50527683373420565763308342400722418096957567440991528289519510258176854777566460223690579187332237513142278834227041495316590217973037404692422150628134141034496 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) / q11EdgeS004G020082E2LogDown)) + ((q11EdgeS004G020082E2LogK : Rat) * L2.lo)) = N3.frac (-12140796380194051043886447756478664968560858951100602200428474494783699560538080754022995610426230430443337488335871462014057644062233487197521607945349368474348706068144979091) (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-554048169055 : Int) * 24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 ≤ (-12140796380216745192233529863680598559472652834315923246833637258708103120211906085709939827588193718675035895278895828050578907053716110255584997158863511681535606278825050989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11791109314607991343147733276425395067888673016369767219839738917272262112054010119822721266175308978857770965560581640516273778535088156704502153517067257066022066358411329536 rfl
  have hInt114 : (-12140796380216745192233529863680598559472652834315923246833637258708103120211906085709939827588193718675035895278895828050578907053716110255584997158863511681535606278825050989 : Int) * 1099511627776 < ((-554048169055 : Int)+1) * 24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12302367635761159659406369812297986974499083064730471718262749723597286102651676556055126017823293656116841668252819341060927214989957908002501511752848390933977933641588670463 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogK : Rat) * L2.hi))) = N3.frac (-554048169055) 1099511627776 := root129_rdn_cert (-554048169055 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-554048169053 : Int)-1) * 24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 < (-12140796380194051043886447756478664968560858951100602200428474494783699560538080754022995610426230430443337488335871462014057644062233487197521607945349368474348706068144979091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12650112354329107850115765465781385595778605370641672054481417983299155961163471703005164057764886402913939120993123995139518887199550128339874503179193481574545258893105168383 rfl
  have hInt118 : (-12140796380194051043886447756478664968560858951100602200428474494783699560538080754022995610426230430443337488335871462014057644062233487197521607945349368474348706068144979091 : Int) * 1099511627776 ≤ (-554048169053 : Int) * 24093476950369151002554103088723382042387756081100238938102488640869548214705686675877847283998602634974612633813400981577200993525046064707003665269915648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11443364596040043152438337622941996446609150710458566883621070657570392253542214972872683226233716232060673512820276986437682106325495936367129162090722166425454741106894831616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) / q11EdgeS004G020082E2LogDown)) + ((q11EdgeS004G020082E2LogK : Rat) * L2.lo))) = N3.frac (-554048169053) 1099511627776 := root129_rup_cert (-554048169053 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G020082E2LogPositive.lo = N3.frac (-554048169055) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G020082E2LogPositive.hi = N3.frac (-554048169053) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-554048169055 : Int) * 1099511627776 = (-554048169055 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogK : Rat) * L2.hi))) = q11EdgeS004G020082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-554048169053 : Int) * 1099511627776 = (-554048169053 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082E2LogY * q11EdgeS004G020082E2LogP6) / ((1 : Rat) - (q11EdgeS004G020082E2LogY ^ 2))))) + ((q11EdgeS004G020082E2LogUp - q11EdgeS004G020082E2LogDown) / q11EdgeS004G020082E2LogDown)) + ((q11EdgeS004G020082E2LogK : Rat) * L2.lo))) = q11EdgeS004G020082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G020082E2LogValue : QI := ⟨((-554048169055 : Rat) / 1099511627776), ((-554048169053 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082E2LogValue_exact : logI q11EdgeS004G020082E2LogArgument = q11EdgeS004G020082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082E2LogArgument q11EdgeS004G020082E2LogK q11EdgeS004G020082E2LogPositive q11EdgeS004G020082E2LogValue q11EdgeS004G020082E2LogK_exact q11EdgeS004G020082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2LogArgument = N3.frac (20028545928666552740112602456156623071077521) (33150653393527298359355878426495338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33150653393527298359355878426495338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33150653393527298359355878426495338024999999 rfl
  have hInt7 : (0 : Int) * 33150653393527298359355878426495338025000000 < (20028545928666552740112602456156623071077521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20028545928666552740112602456156623071077520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082E2LogPositive.lo = N3.frac (-554048169055) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082E2LogPositive.hi = N3.frac (-554048169053) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082E2LogValue.lo = N3.frac (-554048169055) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082E2LogValue.hi = N3.frac (-554048169053) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-554048169055 : Int) * 1099511627776 = (-554048169055 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082E2LogPositive.lo = q11EdgeS004G020082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-554048169053 : Int) * 1099511627776 = (-554048169053 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082E2LogPositive.hi = q11EdgeS004G020082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082E2AtanMagnitude : Rat := ((402878587044289173289 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082E2AtanReduced : Rat := ((402878587044289173289 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082E2AtanRatio : Rat := ((402878587044289173289 : Rat) / 4457155457550000000000)
def q11EdgeS004G020082E2AtanDown : Rat := ((99383944593 : Rat) / 1099511627776)
def q11EdgeS004G020082E2AtanUp : Rat := ((49691972297 : Rat) / 549755813888)
def q11EdgeS004G020082E2AtanIndex : Nat := 0
theorem q11EdgeS004G020082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082E2AtanArgument = q11EdgeS004G020082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082E2AtanArgument = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt5 : (0 : Int) * 4457155457550000000000 ≤ (402878587044289173289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402878587044289173289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082E2AtanMagnitude = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (402878587044289173289 : Int) * 4457155457550000000000 = (402878587044289173289 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082E2AtanArgument = q11EdgeS004G020082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082E2AtanMagnitude = q11EdgeS004G020082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G020082E2AtanMagnitude = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (402878587044289173289 : Int) * 1 ≤ (1 : Int) * 4457155457550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4054276870505710826711 rfl
  have hBridge6 : q11EdgeS004G020082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082E2AtanReduced = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt8 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (402878587044289173289 : Int) * 4457155457550000000000 = (402878587044289173289 : Int) * 4457155457550000000000 := rfl
  have hBridge11 : q11EdgeS004G020082E2AtanMagnitude = q11EdgeS004G020082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082E2AtanIndex_exact : atIdx q11EdgeS004G020082E2AtanReduced = q11EdgeS004G020082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G020082E2AtanReduced = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (402878587044289173289 : Int) * 8 < (1 : Int) * 4457155457550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234126761195686613687 rfl
  have hBridge13 : q11EdgeS004G020082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G020082E2AtanIndex]
theorem q11EdgeS004G020082E2AtanRatio_exact : (q11EdgeS004G020082E2AtanReduced - (q11EdgeS004G020082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082E2AtanReduced * ((q11EdgeS004G020082E2AtanIndex : Rat) / 4)) = q11EdgeS004G020082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G020082E2AtanReduced = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G020082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G020082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G020082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((402878587044289173289 : Int) * 1 - (0 : Int) * 4457155457550000000000) * (4457155457550000000000 : Int) = (402878587044289173289 : Int) * 4457155457550000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G020082E2AtanReduced - ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (402878587044289173289) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402878587044289173289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4457155457550000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G020082E2AtanReduced * ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082E2AtanReduced * ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (402878587044289173289 : Int) * 1 * (4457155457550000000000 : Int) = (402878587044289173289 : Int) * 4457155457550000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082E2AtanReduced - ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082E2AtanReduced * ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (402878587044289173289) (4457155457550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082E2AtanRatio = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt35 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4457155457550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (402878587044289173289 : Int) * 4457155457550000000000 = (402878587044289173289 : Int) * 4457155457550000000000 := rfl
  have hBridge38 : ((q11EdgeS004G020082E2AtanReduced - ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082E2AtanReduced * ((q11EdgeS004G020082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082E2AtanDown_exact : rdn q11EdgeS004G020082E2AtanRatio = q11EdgeS004G020082E2AtanDown := by
  have hBridge1 : q11EdgeS004G020082E2AtanRatio = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt2 : 0 < (4457155457550000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99383944593 : Int) * 4457155457550000000000 ≤ (402878587044289173289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1624530000691729675264 rfl
  have hInt4 : (402878587044289173289 : Int) * 1099511627776 < ((99383944593 : Int)+1) * 4457155457550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2832625456858270324735 rfl
  have hBridge5 : (rdn q11EdgeS004G020082E2AtanRatio) = N3.frac (99383944593) 1099511627776 := root129_rdn_cert (99383944593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99383944593 : Int) * 1099511627776 = (99383944593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082E2AtanRatio) = q11EdgeS004G020082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082E2AtanUp_exact : rup q11EdgeS004G020082E2AtanRatio = q11EdgeS004G020082E2AtanUp := by
  have hBridge1 : q11EdgeS004G020082E2AtanRatio = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt2 : 0 < (4457155457550000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99383944594 : Int)-1) * 4457155457550000000000 < (402878587044289173289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1624530000691729675263 rfl
  have hInt4 : (402878587044289173289 : Int) * 1099511627776 ≤ (99383944594 : Int) * 4457155457550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2832625456858270324736 rfl
  have hBridge5 : (rup q11EdgeS004G020082E2AtanRatio) = N3.frac (99383944594) 1099511627776 := root129_rup_cert (99383944594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082E2AtanUp = N3.frac (49691972297) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99383944594 : Int) * 549755813888 = (49691972297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082E2AtanRatio) = q11EdgeS004G020082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082E2AtanH0 : Rat := ((991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G020082E2AtanH1 : Rat := ((818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G020082E2AtanH2 : Rat := ((135258283131251236476625312369797019712198629979347917487211835030006215357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G020082E2AtanH3 : Rat := ((15975041050440056284692626496429875892297410569671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G020082E2AtanH4 : Rat := ((13209289499775140476347095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G020082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082E2AtanP1 : Rat := ((9877168442864493935649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G020082E2AtanP2 : Rat := ((97558456448718211803732712942489897353051201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G020082E2AtanP3 : Rat := ((963601307369849606949694620942196635199877705687560102391096164449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G020082E2AtanP4 : Rat := ((9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G020082E2AtanP5 : Rat := ((94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G020082E2AtanP6 : Rat := ((928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G020082E2AtanH6_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 6 0 = q11EdgeS004G020082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082E2AtanH5_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 5 1 = q11EdgeS004G020082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9877168442864493935649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH6)) = q11EdgeS004G020082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 5 0 q11EdgeS004G020082E2AtanH6 q11EdgeS004G020082E2AtanH5 q11EdgeS004G020082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5b1634498b5369c : q11EdgeS004G020082E2AtanH4 = N3.frac (13209289499775140476347095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanH4_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 4 2 = q11EdgeS004G020082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH4 = N3.frac (13209289499775140476347095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5b1634498b5369c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9877168442864493935649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9877168442864493935649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH5) = N3.frac (-9877168442864493935649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9877168442864493935649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209289499775140476347095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH5)) = N3.frac (13209289499775140476347095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209289499775140476347095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209289499775140476347095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH5)) = q11EdgeS004G020082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 4 1 q11EdgeS004G020082E2AtanH5 q11EdgeS004G020082E2AtanH4 q11EdgeS004G020082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7a20ed819eafdf4d : q11EdgeS004G020082E2AtanH3 = N3.frac (15975041050440056284692626496429875892297410569671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanH3_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 3 3 = q11EdgeS004G020082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH3 = N3.frac (15975041050440056284692626496429875892297410569671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a20ed819eafdf4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH4 = N3.frac (13209289499775140476347095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5b1634498b5369c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9877168442864493935649 : Int) * (13209289499775140476347095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14496708599982259363986666207033903416835343295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH4) = N3.frac (-14496708599982259363986666207033903416835343295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14496708599982259363986666207033903416835343295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15975041050440056284692626496429875892297410569671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH4)) = N3.frac (15975041050440056284692626496429875892297410569671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15975041050440056284692626496429875892297410569671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15975041050440056284692626496429875892297410569671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH4)) = q11EdgeS004G020082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 3 2 q11EdgeS004G020082E2AtanH4 q11EdgeS004G020082E2AtanH3 q11EdgeS004G020082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37c3e05e324aaa52 : q11EdgeS004G020082E2AtanH2 = N3.frac (135258283131251236476625312369797019712198629979347917487211835030006215357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanH2_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 2 4 = q11EdgeS004G020082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH2 = N3.frac (135258283131251236476625312369797019712198629979347917487211835030006215357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37c3e05e324aaa52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH3 = N3.frac (15975041050440056284692626496429875892297410569671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a20ed819eafdf4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9877168442864493935649 : Int) * (15975041050440056284692626496429875892297410569671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-157788171336871380257719037481541201303526016014948457630368493905101479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH3) = N3.frac (-157788171336871380257719037481541201303526016014948457630368493905101479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-157788171336871380257719037481541201303526016014948457630368493905101479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135258283131251236476625312369797019712198629979347917487211835030006215357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH3)) = N3.frac (135258283131251236476625312369797019712198629979347917487211835030006215357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135258283131251236476625312369797019712198629979347917487211835030006215357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135258283131251236476625312369797019712198629979347917487211835030006215357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH3)) = q11EdgeS004G020082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 2 3 q11EdgeS004G020082E2AtanH3 q11EdgeS004G020082E2AtanH2 q11EdgeS004G020082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39e5a3d51cd33d30 : q11EdgeS004G020082E2AtanH1 = N3.frac (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanH1_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 1 5 = q11EdgeS004G020082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH1 = N3.frac (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39e5a3d51cd33d30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH2 = N3.frac (135258283131251236476625312369797019712198629979347917487211835030006215357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37c3e05e324aaa52
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9877168442864493935649 : Int) * (135258283131251236476625312369797019712198629979347917487211835030006215357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1335968845780025622413664934644826761331480058917919789268781036306459383280877560916904393561693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH2) = N3.frac (-1335968845780025622413664934644826761331480058917919789268781036306459383280877560916904393561693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1335968845780025622413664934644826761331480058917919789268781036306459383280877560916904393561693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH2)) = N3.frac (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH2)) = q11EdgeS004G020082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 1 4 q11EdgeS004G020082E2AtanH2 q11EdgeS004G020082E2AtanH1 q11EdgeS004G020082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b0171e97f9213d3 : q11EdgeS004G020082E2AtanH0 = N3.frac (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanH0_exact : hsum (-q11EdgeS004G020082E2AtanDown ^ 2) 0 6 = q11EdgeS004G020082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge8 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (-9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082E2AtanH0 = N3.frac (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b0171e97f9213d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082E2AtanH1 = N3.frac (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39e5a3d51cd33d30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9877168442864493935649 : Int) * (818347102292210304854842362071343083838046800930557557061804675902635216275703979076089690289896681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2694317391356740530908998681738321475160886309112282993045661042148608279947269381037583679607499884068589094499757560323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH1) = N3.frac (-2694317391356740530908998681738321475160886309112282993045661042148608279947269381037583679607499884068589094499757560323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2694317391356740530908998681738321475160886309112282993045661042148608279947269381037583679607499884068589094499757560323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH1)) = N3.frac (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082E2AtanDown ^ 2)) * q11EdgeS004G020082E2AtanH1)) = q11EdgeS004G020082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082E2AtanDown ^ 2) 0 5 q11EdgeS004G020082E2AtanH1 q11EdgeS004G020082E2AtanH0 q11EdgeS004G020082E2AtanH1_exact hBridge33
theorem q11EdgeS004G020082E2AtanP0_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a6225708f8ce4cb : q11EdgeS004G020082E2AtanP1 = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP1_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP1 = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a6225708f8ce4cb
  have hBridge2 : q11EdgeS004G020082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP0 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9877168442864493935649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9877168442864493935649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP0 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 0 q11EdgeS004G020082E2AtanP0 q11EdgeS004G020082E2AtanP1 q11EdgeS004G020082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4acc0163f3bcf42 : q11EdgeS004G020082E2AtanP2 = N3.frac (97558456448718211803732712942489897353051201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP2_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP2 = N3.frac (97558456448718211803732712942489897353051201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4acc0163f3bcf42
  have hBridge2 : q11EdgeS004G020082E2AtanP1 = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a6225708f8ce4cb
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9877168442864493935649 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97558456448718211803732712942489897353051201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP1 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (97558456448718211803732712942489897353051201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97558456448718211803732712942489897353051201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97558456448718211803732712942489897353051201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP1 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 1 q11EdgeS004G020082E2AtanP1 q11EdgeS004G020082E2AtanP2 q11EdgeS004G020082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_607818869c7de2ab : q11EdgeS004G020082E2AtanP3 = N3.frac (963601307369849606949694620942196635199877705687560102391096164449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP3_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP3 = N3.frac (963601307369849606949694620942196635199877705687560102391096164449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_607818869c7de2ab
  have hBridge2 : q11EdgeS004G020082E2AtanP2 = N3.frac (97558456448718211803732712942489897353051201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4acc0163f3bcf42
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97558456448718211803732712942489897353051201 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (963601307369849606949694620942196635199877705687560102391096164449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP2 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (963601307369849606949694620942196635199877705687560102391096164449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963601307369849606949694620942196635199877705687560102391096164449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (963601307369849606949694620942196635199877705687560102391096164449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP2 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 2 q11EdgeS004G020082E2AtanP2 q11EdgeS004G020082E2AtanP3 q11EdgeS004G020082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58a82f9df6733c31 : q11EdgeS004G020082E2AtanP4 = N3.frac (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP4_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP4 = N3.frac (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a82f9df6733c31
  have hBridge2 : q11EdgeS004G020082E2AtanP3 = N3.frac (963601307369849606949694620942196635199877705687560102391096164449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_607818869c7de2ab
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (963601307369849606949694620942196635199877705687560102391096164449 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP3 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP3 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 3 q11EdgeS004G020082E2AtanP3 q11EdgeS004G020082E2AtanP4 q11EdgeS004G020082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d5b61487466e539 : q11EdgeS004G020082E2AtanP5 = N3.frac (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP5_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP5 = N3.frac (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d5b61487466e539
  have hBridge2 : q11EdgeS004G020082E2AtanP4 = N3.frac (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a82f9df6733c31
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9517652424656448046654310627060594156171823222575719960868955121739213257077744527542401 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP4 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP4 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 4 q11EdgeS004G020082E2AtanP4 q11EdgeS004G020082E2AtanP5 q11EdgeS004G020082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73bd503189a588d5 : q11EdgeS004G020082E2AtanP6 = N3.frac (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanP6_exact : (q11EdgeS004G020082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G020082E2AtanP6 = N3.frac (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73bd503189a588d5
  have hBridge2 : q11EdgeS004G020082E2AtanP5 = N3.frac (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d5b61487466e539
  have hBridge3 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99383944593 : Int) * (99383944593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9877168442864493935649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082E2AtanDown ^ 2) = (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanDown) := pow_two q11EdgeS004G020082E2AtanDown
  have hBridge10 : (q11EdgeS004G020082E2AtanDown ^ 2) = N3.frac (9877168442864493935649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94007456178969404140957000827445415182088529986096952754088696681838116623851019774404058345492544318212953249 : Int) * (9877168442864493935649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082E2AtanP5 * (q11EdgeS004G020082E2AtanDown ^ 2)) = N3.frac (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082E2AtanP5 * (q11EdgeS004G020082E2AtanDown ^ 2)) = q11EdgeS004G020082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082E2AtanDown ^ 2) 5 q11EdgeS004G020082E2AtanP5 q11EdgeS004G020082E2AtanP6 q11EdgeS004G020082E2AtanP5_exact hBridge19
def q11EdgeS004G020082E2AtanSeries : QI := ⟨((1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Rat) / (5005 * 2 ^ 520)), ((1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G020082E2AtanShifted : QI := ⟨((1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Rat) / (5005 * 2 ^ 520)), ((1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G020082E2AtanPositive : QI := ⟨((1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Rat) / (5005 * 2 ^ 520)), ((1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G020082E2AtanValue : QI := ⟨((99114601409 : Rat) / 1099511627776), ((99114601411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7f2bf10b31a7c13 : q11EdgeS004G020082E2AtanSeries.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e99838431301390 : q11EdgeS004G020082E2AtanSeries.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanSeries_exact : atser q11EdgeS004G020082E2AtanRatio = q11EdgeS004G020082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082E2AtanRatio q11EdgeS004G020082E2AtanDown q11EdgeS004G020082E2AtanUp q11EdgeS004G020082E2AtanH0 q11EdgeS004G020082E2AtanP6 q11EdgeS004G020082E2AtanSeries
    q11EdgeS004G020082E2AtanDown_exact q11EdgeS004G020082E2AtanUp_exact q11EdgeS004G020082E2AtanH0_exact q11EdgeS004G020082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2AtanDown = N3.frac (99383944593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G020082E2AtanUp = N3.frac (49691972297) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G020082E2AtanH0 = N3.frac (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b0171e97f9213d3
  have hBridge7 : q11EdgeS004G020082E2AtanP6 = N3.frac (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73bd503189a588d5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99383944593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99383944593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G020082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (99383944593 : Int) * (991471885672103066486619882539421250141775843930138769446758191226000726196536590551375877333245565218754132115008027389437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (98536386951153521725491625582150009662377043867778726825497817340273754913294356143855067512804041850563628590607759697822033241464141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) = N3.frac (98536386951153521725491625582150009662377043867778726825497817340273754913294356143855067512804041850563628590607759697822033241464141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99383944593 : Int) * (928527479564883378437112771742384097912710148534332049754271767273629707140724117644916545074242380198792060683682637442719251473601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) = N3.frac (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat)) = N3.frac (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((98536386951153521725491625582150009662377043867778726825497817340273754913294356143855067512804041850563628590607759697822033241464141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) - ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat))) = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((98536386951153521725491625582150009662377043867778726825497817340273754913294356143855067512804041850563628590607759697822033241464141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92280723582154309431100666641737757256681072352404856591042664583786605484472542161921199563767491785129190484515408938803317299706795386189393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1548601370638273319760101152618498557647402874226766473151248402090922997851655313670033464469282557660545609147135595472489043417941163338815269953281980968913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) + ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat))) = N3.frac (1548601370638273319760101152618498557647402874226766473151248402090922997851655313670033464469282557660545609147135595472489043417941163338815269953281980968913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((49691972297 : Int) * 1099511627776 - (99383944593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G020082E2AtanUp - q11EdgeS004G020082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1548601370638273319760101152618498557647402874226766473151248402090922997851655313670033464469282557660545609147135595472489043417941163338815269953281980968913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) + ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G020082E2AtanUp - q11EdgeS004G020082E2AtanDown)) = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G020082E2AtanSeries.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f2bf10b31a7c13
  have hBridge52 : q11EdgeS004G020082E2AtanSeries.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e99838431301390
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) - ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat))) = q11EdgeS004G020082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanH0) + ((q11EdgeS004G020082E2AtanDown * q11EdgeS004G020082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G020082E2AtanUp - q11EdgeS004G020082E2AtanDown)) = q11EdgeS004G020082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_43b9e62b83660a51 : q11EdgeS004G020082E2AtanShifted.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f73d1e6c3091ce17 : q11EdgeS004G020082E2AtanShifted.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanShifted_exact : atanS q11EdgeS004G020082E2AtanReduced = q11EdgeS004G020082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082E2AtanReduced q11EdgeS004G020082E2AtanRatio q11EdgeS004G020082E2AtanIndex q11EdgeS004G020082E2AtanSeries q11EdgeS004G020082E2AtanShifted
    q11EdgeS004G020082E2AtanIndex_exact q11EdgeS004G020082E2AtanRatio_exact q11EdgeS004G020082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2AtanSeries.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7f2bf10b31a7c13
  have hBridge5 : q11EdgeS004G020082E2AtanSeries.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e99838431301390
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G020082E2AtanSeries.lo) = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G020082E2AtanSeries.hi) = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G020082E2AtanShifted.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b9e62b83660a51
  have hBridge17 : q11EdgeS004G020082E2AtanShifted.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f73d1e6c3091ce17
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G020082E2AtanSeries.lo) = q11EdgeS004G020082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G020082E2AtanSeries.hi) = q11EdgeS004G020082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G020082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_94e70dcefbe8ee57 : q11EdgeS004G020082E2AtanPositive.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf4ca8c8fd11f791 : q11EdgeS004G020082E2AtanPositive.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G020082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082E2AtanPositive_exact : atanP q11EdgeS004G020082E2AtanMagnitude = q11EdgeS004G020082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082E2AtanMagnitude q11EdgeS004G020082E2AtanReduced q11EdgeS004G020082E2AtanShifted q11EdgeS004G020082E2AtanPositive
    q11EdgeS004G020082E2AtanReduced_exact q11EdgeS004G020082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2AtanMagnitude = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt5 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (402878587044289173289 : Int) * 1 ≤ (1 : Int) * 4457155457550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4054276870505710826711 rfl
  have hBridge8 : q11EdgeS004G020082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082E2AtanShifted.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43b9e62b83660a51
  have hBridge10 : q11EdgeS004G020082E2AtanShifted.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f73d1e6c3091ce17
  have hBridge11 : q11EdgeS004G020082E2AtanPositive.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94e70dcefbe8ee57
  have hBridge12 : q11EdgeS004G020082E2AtanPositive.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf4ca8c8fd11f791
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt15 : (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G020082E2AtanShifted.lo = q11EdgeS004G020082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G020082E2AtanShifted.hi = q11EdgeS004G020082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G020082E2AtanValue_exact : atanI q11EdgeS004G020082E2AtanArgument = q11EdgeS004G020082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082E2AtanArgument q11EdgeS004G020082E2AtanMagnitude q11EdgeS004G020082E2AtanPositive q11EdgeS004G020082E2AtanValue
    q11EdgeS004G020082E2AtanMagnitude_exact q11EdgeS004G020082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2AtanArgument = N3.frac (402878587044289173289) (4457155457550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4457155457550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4457155457549999999999 rfl
  have hInt7 : (0 : Int) * 4457155457550000000000 ≤ (402878587044289173289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402878587044289173289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082E2AtanPositive.lo = N3.frac (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94e70dcefbe8ee57
  have hBridge10 : q11EdgeS004G020082E2AtanPositive.hi = N3.frac (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf4ca8c8fd11f791
  have hInt11 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (99114601409 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) ≤ (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3758177791012660847567521382144525546382454692430110725610589622006341498007556391412778072470956880432001450454063704914641692444797812087790005591715986014208 rfl
  have hInt13 : (1548601370638202263602942893800236610134088736153678828725537050351347894999925797983810420611817878336881508178461045995815966553058284784494495720834615136303 : Int) * 1099511627776 < ((99114601409 : Int)+1) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13420978353464189964174685367556660979834307146178511061399055184605480318445077879023927428284333143398682568803117142323256082524493089053176500206799444508671 rfl
  have hBridge14 : (rdn q11EdgeS004G020082E2AtanPositive.lo) = N3.frac (99114601409) 1099511627776 := root129_rdn_cert (99114601409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5005 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt16 : ((99114601411 : Int)-1) * ((5005 * 2 ^ 520 : Nat) : Int) < (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3836304862033245275276621447668428931557466673257491783512100197114080867030781000535205764058723293154973730734327389616382303298553926458590208448102628589567 rfl
  have hInt17 : (1548601370653897671254432693736563451782517671587038206855286582700973078434580299222826391397984689706378386462790529262751683565532880457090107821239963299793 : Int) * 1099511627776 ≤ (99114601411 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13342851282443605536465585302032757594659295165351130003497544609497740949421853269901499736696566730675710288522853457621515471670736974682376297350412801933312 rfl
  have hBridge18 : (rup q11EdgeS004G020082E2AtanPositive.hi) = N3.frac (99114601411) 1099511627776 := root129_rup_cert (99114601411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082E2AtanValue.lo = N3.frac (99114601409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G020082E2AtanValue.hi = N3.frac (99114601411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (99114601409 : Int) * 1099511627776 = (99114601409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082E2AtanPositive.lo) = q11EdgeS004G020082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99114601411 : Int) * 1099511627776 = (99114601411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082E2AtanPositive.hi) = q11EdgeS004G020082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082E2 : EV := ⟨⟨((-4898151687 : Rat) / 274877906944), ((-9796303373 : Rat) / 549755813888)⟩, ⟨((-554048169055 : Rat) / 2199023255552), ((-554048169053 : Rat) / 2199023255552)⟩, ⟨((99114601409 : Rat) / 1099511627776), ((99114601411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G020082E2AtU_exact : edge q11EdgeS004G020082E2U q11EdgeS004G020082Y = q11EdgeS004G020082E2 := by
  refine q11Edge082_exact q11EdgeS004G020082E2U q11EdgeS004G020082Y q11EdgeS004G020082E2LogArgument q11EdgeS004G020082E2AtanArgument q11EdgeS004G020082E2LogValue q11EdgeS004G020082E2AtanValue q11EdgeS004G020082E2
    q11EdgeS004G020082E2LogArgument_exact q11EdgeS004G020082E2AtanArgument_exact q11EdgeS004G020082E2LogValue_exact q11EdgeS004G020082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082E2U = N3.frac (402878587044289173289) (5757660409708729805000) := rfl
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
  have hInt18 : (0 : Int) * 5757660409708729805000 ≤ (402878587044289173289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402878587044289173289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082E2LogValue.lo = N3.frac (-554048169055) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082E2LogValue.hi = N3.frac (-554048169053) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-554048169055 : Int) * (2199023255552 : Int) = (-554048169055 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) = N3.frac (-554048169055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-554048169053 : Int) * (2199023255552 : Int) = (-554048169053 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) = N3.frac (-554048169053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082E2AtanValue.lo = N3.frac (99114601409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G020082E2AtanValue.hi = N3.frac (99114601411) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-554048169055 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2753071424607 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2753071424607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (402878587044289173289 : Int) * (-2753071424607 : Int) * (12661229138520553163865834127360000 : Int) = (-1109153525577676447710413521722423 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1109153525577676447710413521722423) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (99114601409 : Int) * (9891585264469182159270182912 : Int) = (690264354051589483887421875 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.lo) = N3.frac (690264354051589483887421875) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12661229138520553163865834127360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1109153525577676447710413521722423 : Int) * 9891585264469182159270182912 + (690264354051589483887421875 : Int) * 12661229138520553163865834127360000) * (12661229138520553163865834127360000 : Int) = (-225615152391641908334513521722423 : Int) * 12661229138520553163865834127360000 * 9891585264469182159270182912 := rfl
  have hBridge57 : ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.lo)) = N3.frac (-225615152391641908334513521722423) (12661229138520553163865834127360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-554048169053 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2753071424605 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2753071424605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (402878587044289173289 : Int) * (-2753071424605 : Int) * (2532245827704110632773166825472000 : Int) = (-221830705115374138107264988675169 : Int) * 5757660409708729805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) - (1 : Rat))) = N3.frac (-221830705115374138107264988675169) (2532245827704110632773166825472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (99114601411 : Int) * (9891585264469182159270182912 : Int) = (690264354065518094692265625 : Int) * 1151532081941745961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.hi) = N3.frac (690264354065518094692265625) (9891585264469182159270182912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9891585264469182159270182912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2532245827704110632773166825472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-221830705115374138107264988675169 : Int) * 9891585264469182159270182912 + (690264354065518094692265625 : Int) * 2532245827704110632773166825472000) * (2532245827704110632773166825472000 : Int) = (-45123030474601505866044988675169 : Int) * 2532245827704110632773166825472000 * 9891585264469182159270182912 := rfl
  have hBridge77 : ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.hi)) = N3.frac (-45123030474601505866044988675169) (2532245827704110632773166825472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12661229138520553163865834127360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-19592606748 : Int) * 12661229138520553163865834127360000 ≤ (-225615152391641908334513521722423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 287522564870548100258579456458752 rfl
  have hInt80 : (-225615152391641908334513521722423 : Int) * 1099511627776 < ((-19592606748 : Int)+1) * 12661229138520553163865834127360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12373706573650005063607254670901247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.lo))) = N3.frac (-19592606748) 1099511627776 := root129_rdn_cert (-19592606748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2532245827704110632773166825472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-19592606746 : Int)-1) * 2532245827704110632773166825472000 < (-45123030474601505866044988675169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1623001963590049559816725757689855 rfl
  have hInt84 : (-45123030474601505866044988675169 : Int) * 1099511627776 ≤ (-19592606746 : Int) * 2532245827704110632773166825472000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909243864114061072956441067782144 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.hi))) = N3.frac (-19592606746) 1099511627776 := root129_rup_cert (-19592606746 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082E2.g.lo = N3.frac (-4898151687) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-19592606748 : Int) * 274877906944 = (-4898151687 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.lo))) = q11EdgeS004G020082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082E2.g.hi = N3.frac (-9796303373) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-19592606746 : Int) * 549755813888 = (-9796303373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082E2AtanValue.hi))) = q11EdgeS004G020082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082E2.l.lo = N3.frac (-554048169055) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-554048169055 : Int) * 2199023255552 = (-554048169055 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.lo) = q11EdgeS004G020082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082E2.l.hi = N3.frac (-554048169053) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-554048169053 : Int) * 2199023255552 = (-554048169053 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082E2LogValue.hi) = q11EdgeS004G020082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082E2.a.lo = N3.frac (99114601409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (99114601409 : Int) * 1099511627776 = (99114601409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G020082E2AtanValue.lo = q11EdgeS004G020082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082E2.a.hi = N3.frac (99114601411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (99114601411 : Int) * 1099511627776 = (99114601411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G020082E2AtanValue.hi = q11EdgeS004G020082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082E2_exact : edge (q11EdgeS004G020082X - 2) q11EdgeS004G020082Y = q11EdgeS004G020082E2 := by
  rw [q11EdgeS004G020082E2U_exact]
  exact q11EdgeS004G020082E2AtU_exact

end Li2Lean.P0.Q11Data
end
