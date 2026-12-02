/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G030.Coordinates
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
def q11EdgeS004G030082E2U : Rat := ((-776105215142568406351 : Rat) / 6305973962953478005000)
def q11EdgeS004G030082E2LogArgument : Rat := ((34845629600593162422449326191419463857135201 : Rat) / 39765307621447192390648531926018780025000000)
def q11EdgeS004G030082E2AtanArgument : Rat := ((-776105215142568406351 : Rat) / 5851776678550000000000)
theorem q11EdgeS004G030082E2U_exact : q11EdgeS004G030082X - 2 = q11EdgeS004G030082E2U := by
  have hBridge1 : q11EdgeS004G030082X = N3.frac (11835842710764387603649) (6305973962953478005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11835842710764387603649 : Int) * 1 - (2 : Int) * 6305973962953478005000) * (6305973962953478005000 : Int) = (-776105215142568406351 : Int) * 6305973962953478005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082X - (2 : Rat)) = N3.frac (-776105215142568406351) (6305973962953478005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G030082E2U = N3.frac (-776105215142568406351) (6305973962953478005000) := rfl
  have hInt9 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-776105215142568406351 : Int) * 6305973962953478005000 = (-776105215142568406351 : Int) * 6305973962953478005000 := rfl
  have hBridge12 : (q11EdgeS004G030082X - (2 : Rat)) = q11EdgeS004G030082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G030082E2LogArgument_exact : q11EdgeS004G030082E2U ^ 2 + q11EdgeS004G030082Y ^ 2 = q11EdgeS004G030082E2LogArgument := by
  have hBridge1 : q11EdgeS004G030082E2U = N3.frac (-776105215142568406351) (6305973962953478005000) := rfl
  have hInt2 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-776105215142568406351 : Int) * (-776105215142568406351 : Int) * (39765307621447192390648531926018780025000000 : Int) = (602339304971492392346826191419463857135201 : Int) * 6305973962953478005000 * 6305973962953478005000 := rfl
  have hBridge6 : (q11EdgeS004G030082E2U * q11EdgeS004G030082E2U) = N3.frac (602339304971492392346826191419463857135201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2U ^ 2) = (q11EdgeS004G030082E2U * q11EdgeS004G030082E2U) := pow_two q11EdgeS004G030082E2U
  have hBridge8 : (q11EdgeS004G030082E2U ^ 2) = N3.frac (602339304971492392346826191419463857135201) (39765307621447192390648531926018780025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt10 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170355335710000000 : Int) * (1170355335710000000 : Int) * (1590612304857887695625941277040751201 : Int) = (1369731611824866801204100000000000000 : Int) * 1261194792590695601 * 1261194792590695601 := rfl
  have hBridge14 : (q11EdgeS004G030082Y * q11EdgeS004G030082Y) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G030082Y ^ 2) = (q11EdgeS004G030082Y * q11EdgeS004G030082Y) := pow_two q11EdgeS004G030082Y
  have hBridge16 : (q11EdgeS004G030082Y ^ 2) = N3.frac (1369731611824866801204100000000000000) (1590612304857887695625941277040751201) := hBridge15.trans hBridge14
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1590612304857887695625941277040751201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602339304971492392346826191419463857135201 : Int) * 1590612304857887695625941277040751201 + (1369731611824866801204100000000000000 : Int) * 39765307621447192390648531926018780025000000) * (39765307621447192390648531926018780025000000 : Int) = (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 * 1590612304857887695625941277040751201 := rfl
  have hBridge21 : ((q11EdgeS004G030082E2U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G030082E2LogArgument = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := rfl
  have hInt23 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 = (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 := rfl
  have hBridge26 : ((q11EdgeS004G030082E2U ^ 2) + (q11EdgeS004G030082Y ^ 2)) = q11EdgeS004G030082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G030082E2AtanArgument_exact : q11EdgeS004G030082E2U / q11EdgeS004G030082Y = q11EdgeS004G030082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G030082E2U = N3.frac (-776105215142568406351) (6305973962953478005000) := rfl
  have hBridge2 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
  have hInt3 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1170355335710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-776105215142568406351 : Int) * 1261194792590695601 * (5851776678550000000000 : Int) = (-776105215142568406351 : Int) * 6305973962953478005000 * (1170355335710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G030082E2U / q11EdgeS004G030082Y) = N3.frac (-776105215142568406351) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G030082E2AtanArgument = N3.frac (-776105215142568406351) (5851776678550000000000) := rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-776105215142568406351 : Int) * 5851776678550000000000 = (-776105215142568406351 : Int) * 5851776678550000000000 := rfl
  have hBridge13 : (q11EdgeS004G030082E2U / q11EdgeS004G030082Y) = q11EdgeS004G030082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G030082E2LogK : Int := 0
def q11EdgeS004G030082E2LogDown : Rat := ((240870605653 : Rat) / 274877906944)
def q11EdgeS004G030082E2LogUp : Rat := ((963482422613 : Rat) / 1099511627776)
def q11EdgeS004G030082E2LogY : Rat := ((-34007301291 : Rat) / 515748512597)
theorem q11EdgeS004G030082E2LogK_exact : logRed q11EdgeS004G030082E2LogArgument = q11EdgeS004G030082E2LogK := by
  have hBridge1 : q11EdgeS004G030082E2LogArgument = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := rfl
  have hInt2 : (39765307621447192390648531926018780025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13217930571030636763650849131285423963904801 : Int) * 34845629600593162422449326191419463857135201 + (-11582636733233151206076815564314698351980054 : Int) * 39765307621447192390648531926018780025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G030082E2LogArgument.num = (34845629600593162422449326191419463857135201 : Int) ∧ q11EdgeS004G030082E2LogArgument.den = (39765307621447192390648531926018780025000000 : Nat) := N3.canonical hInt2 (13217930571030636763650849131285423963904801) (-11582636733233151206076815564314698351980054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34845629600593162422449326191419463857135201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34845629600593162422449326191419463857135201 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34845629600593162422449326191419463857135201 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 39765307621447192390648531926018780025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39765307621447192390648531926018780025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39765307621447192390648531926018780025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34845629600593162422449326191419463857135201 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G030082E2LogArgument / pow2z (0 : Int)) = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34845629600593162422449326191419463857135201 : Int) * 3 ≤ (4 : Int) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54524341684009282295246149129816728528594397 rfl
  have hBridge42 : (q11EdgeS004G030082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt45 : (2 : Int) * 39765307621447192390648531926018780025000000 ≤ (34845629600593162422449326191419463857135201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25006273558885102486050914722220831521405603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G030082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G030082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G030082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34845629600593162422449326191419463857135201 : Int) - (Nat.log2 39765307621447192390648531926018780025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G030082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G030082E2LogDown_exact : rdn (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK) = q11EdgeS004G030082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G030082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G030082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogArgument = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34845629600593162422449326191419463857135201 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK) = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (963482422612 : Int) * 39765307621447192390648531926018780025000000 ≤ (34845629600593162422449326191419463857135201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4388416275114571700204734872210438318942976 rfl
  have hInt18 : (34845629600593162422449326191419463857135201 : Int) * 1099511627776 < ((963482422612 : Int)+1) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35376891346332620690443797053808341706057023 rfl
  have hBridge19 : (rdn (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK)) = N3.frac (963482422612) 1099511627776 := root129_rdn_cert (963482422612 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082E2LogDown = N3.frac (240870605653) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (963482422612 : Int) * 274877906944 = (240870605653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK)) = q11EdgeS004G030082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082E2LogUp_exact : rup (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK) = q11EdgeS004G030082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G030082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G030082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G030082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogArgument = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := rfl
  have hInt10 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39765307621447192390648531926018780025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34845629600593162422449326191419463857135201 : Int) * 1 * (39765307621447192390648531926018780025000000 : Int) = (34845629600593162422449326191419463857135201 : Int) * 39765307621447192390648531926018780025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK) = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (39765307621447192390648531926018780025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((963482422613 : Int)-1) * 39765307621447192390648531926018780025000000 < (34845629600593162422449326191419463857135201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4388416275114571700204734872210438318942975 rfl
  have hInt18 : (34845629600593162422449326191419463857135201 : Int) * 1099511627776 ≤ (963482422613 : Int) * 39765307621447192390648531926018780025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35376891346332620690443797053808341706057024 rfl
  have hBridge19 : (rup (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK)) = N3.frac (963482422613) 1099511627776 := root129_rup_cert (963482422613 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G030082E2LogUp = N3.frac (963482422613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (963482422613 : Int) * 1099511627776 = (963482422613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G030082E2LogArgument / pow2z q11EdgeS004G030082E2LogK)) = q11EdgeS004G030082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G030082E2LogY_exact : logCoordinate q11EdgeS004G030082E2LogDown = q11EdgeS004G030082E2LogY := by
  have hBridge1 : q11EdgeS004G030082E2LogDown = N3.frac (240870605653) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((240870605653 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34007301291 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G030082E2LogDown - (1 : Rat)) = N3.frac (-34007301291) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((240870605653 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (515748512597 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G030082E2LogDown + (1 : Rat)) = N3.frac (515748512597) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34007301291 : Int) * 274877906944 * (515748512597 : Int) = (-34007301291 : Int) * 274877906944 * (515748512597 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G030082E2LogDown - (1 : Rat)) / (q11EdgeS004G030082E2LogDown + (1 : Rat))) = N3.frac (-34007301291) (515748512597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G030082E2LogDown = ((q11EdgeS004G030082E2LogDown - (1 : Rat)) / (q11EdgeS004G030082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G030082E2LogDown = N3.frac (-34007301291) (515748512597) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt23 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34007301291 : Int) * 515748512597 = (-34007301291 : Int) * 515748512597 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G030082E2LogDown = q11EdgeS004G030082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G030082E2LogH0 : Rat := ((513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348 : Rat) / 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865)
def q11EdgeS004G030082E2LogH1 : Rat := ((1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729 : Rat) / 5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955)
def q11EdgeS004G030082E2LogH2 : Rat := ((1453683402538555891118719340085695967128201789702403531793620677583571808 : Rat) / 7245838240927452824679905472679609473779983266645804936589708295981522665)
def q11EdgeS004G030082E2LogH3 : Rat := ((780936940595165416573401653174829570994556706055 : Rat) / 5448069783997962761682902758659327808750869304637)
def q11EdgeS004G030082E2LogH4 : Rat := ((2936370279576068196928628 : Rat) / 26333656296355768900756491)
def q11EdgeS004G030082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082E2LogP1 : Rat := ((1156496541096850266681 : Rat) / 265996528246017867684409)
def q11EdgeS004G030082E2LogP2 : Rat := ((1337484249568978677832388074998180818755761 : Rat) / 70754153038934581320557178683887374139621679281)
def q11EdgeS004G030082E2LogP3 : Rat := ((1546795908398040288068302930757914266266243561209055379455099241 : Rat) / 18820359067344033310856897331635349282545411082196895939194047522029929)
def q11EdgeS004G030082E2LogP4 : Rat := ((1788864117845094040559065760558887558498461537741014455268460897320549390956170689121 : Rat) / 5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961)
def q11EdgeS004G030082E2LogP5 : Rat := ((2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401 : Rat) / 1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049)
def q11EdgeS004G030082E2LogP6 : Rat := ((2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081 : Rat) / 354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041)
theorem q11EdgeS004G030082E2LogH6_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 6 0 = q11EdgeS004G030082E2LogH6 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G030082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G030082E2LogH5_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 5 1 = q11EdgeS004G030082E2LogH5 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 265996528246017867684409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH6)) = q11EdgeS004G030082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 5 0 q11EdgeS004G030082E2LogH6 q11EdgeS004G030082E2LogH5 q11EdgeS004G030082E2LogH6_exact hBridge32
theorem q11EdgeS004G030082E2LogH4_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 4 2 = q11EdgeS004G030082E2LogH4 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH4 = N3.frac (2936370279576068196928628) (26333656296355768900756491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2925961810706196544528499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (1 : Int) * (2925961810706196544528499 : Int) = (1156496541096850266681 : Int) * 265996528246017867684409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH5) = N3.frac (1156496541096850266681) (2925961810706196544528499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2925961810706196544528499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26333656296355768900756491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2925961810706196544528499 + (1156496541096850266681 : Int) * 9) * (26333656296355768900756491 : Int) = (2936370279576068196928628 : Int) * 9 * 2925961810706196544528499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH5)) = N3.frac (2936370279576068196928628) (26333656296355768900756491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26333656296355768900756491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26333656296355768900756491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2936370279576068196928628 : Int) * 26333656296355768900756491 = (2936370279576068196928628 : Int) * 26333656296355768900756491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH5)) = q11EdgeS004G030082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 4 1 q11EdgeS004G030082E2LogH5 q11EdgeS004G030082E2LogH4 q11EdgeS004G030082E2LogH5_exact hBridge32
theorem q11EdgeS004G030082E2LogH3_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 3 3 = q11EdgeS004G030082E2LogH3 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH3 = N3.frac (780936940595165416573401653174829570994556706055) (5448069783997962761682902758659327808750869304637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH4 = N3.frac (2936370279576068196928628) (26333656296355768900756491) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26333656296355768900756491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778295683428280394526128965522761115535838472091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (2936370279576068196928628 : Int) * (778295683428280394526128965522761115535838472091 : Int) = (377322452412146006753241093152636494102604852 : Int) * 265996528246017867684409 * 26333656296355768900756491 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH4) = N3.frac (377322452412146006753241093152636494102604852) (778295683428280394526128965522761115535838472091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (778295683428280394526128965522761115535838472091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5448069783997962761682902758659327808750869304637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 778295683428280394526128965522761115535838472091 + (377322452412146006753241093152636494102604852 : Int) * 7) * (5448069783997962761682902758659327808750869304637 : Int) = (780936940595165416573401653174829570994556706055 : Int) * 7 * 778295683428280394526128965522761115535838472091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH4)) = N3.frac (780936940595165416573401653174829570994556706055) (5448069783997962761682902758659327808750869304637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5448069783997962761682902758659327808750869304637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5448069783997962761682902758659327808750869304637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (780936940595165416573401653174829570994556706055 : Int) * 5448069783997962761682902758659327808750869304637 = (780936940595165416573401653174829570994556706055 : Int) * 5448069783997962761682902758659327808750869304637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH4)) = q11EdgeS004G030082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 3 2 q11EdgeS004G030082E2LogH4 q11EdgeS004G030082E2LogH3 q11EdgeS004G030082E2LogH4_exact hBridge32
theorem q11EdgeS004G030082E2LogH2_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 2 4 = q11EdgeS004G030082E2LogH2 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH2 = N3.frac (1453683402538555891118719340085695967128201789702403531793620677583571808) (7245838240927452824679905472679609473779983266645804936589708295981522665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH3 = N3.frac (780936940595165416573401653174829570994556706055) (5448069783997962761682902758659327808750869304637) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5448069783997962761682902758659327808750869304637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1449167648185490564935981094535921894755996653329160987317941659196304533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (780936940595165416573401653174829570994556706055 : Int) * (1449167648185490564935981094535921894755996653329160987317941659196304533 : Int) = (903150870613065236547649109954814474441027274648508895135803677453455 : Int) * 265996528246017867684409 * 5448069783997962761682902758659327808750869304637 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH3) = N3.frac (903150870613065236547649109954814474441027274648508895135803677453455) (1449167648185490564935981094535921894755996653329160987317941659196304533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1449167648185490564935981094535921894755996653329160987317941659196304533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7245838240927452824679905472679609473779983266645804936589708295981522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1449167648185490564935981094535921894755996653329160987317941659196304533 + (903150870613065236547649109954814474441027274648508895135803677453455 : Int) * 5) * (7245838240927452824679905472679609473779983266645804936589708295981522665 : Int) = (1453683402538555891118719340085695967128201789702403531793620677583571808 : Int) * 5 * 1449167648185490564935981094535921894755996653329160987317941659196304533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH3)) = N3.frac (1453683402538555891118719340085695967128201789702403531793620677583571808) (7245838240927452824679905472679609473779983266645804936589708295981522665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7245838240927452824679905472679609473779983266645804936589708295981522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7245838240927452824679905472679609473779983266645804936589708295981522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453683402538555891118719340085695967128201789702403531793620677583571808 : Int) * 7245838240927452824679905472679609473779983266645804936589708295981522665 = (1453683402538555891118719340085695967128201789702403531793620677583571808 : Int) * 7245838240927452824679905472679609473779983266645804936589708295981522665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH3)) = q11EdgeS004G030082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 2 3 q11EdgeS004G030082E2LogH3 q11EdgeS004G030082E2LogH2 q11EdgeS004G030082E2LogH3_exact hBridge32
theorem q11EdgeS004G030082E2LogH1_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 1 5 = q11EdgeS004G030082E2LogH1 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH1 = N3.frac (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729) (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH2 = N3.frac (1453683402538555891118719340085695967128201789702403531793620677583571808) (7245838240927452824679905472679609473779983266645804936589708295981522665) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7245838240927452824679905472679609473779983266645804936589708295981522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (1453683402538555891118719340085695967128201789702403531793620677583571808 : Int) * (1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985 : Int) = (1681179826885740132419574147598381597079907061150691656954165101172365459255640976269313329248 : Int) * 265996528246017867684409 * 7245838240927452824679905472679609473779983266645804936589708295981522665 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH2) = N3.frac (1681179826885740132419574147598381597079907061150691656954165101172365459255640976269313329248) (1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985 + (1681179826885740132419574147598381597079907061150691656954165101172365459255640976269313329248 : Int) * 3) * (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 : Int) = (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729 : Int) * 3 * 1927367816318935624867768517406767338857996306609405069794300309803540381019311662599873500629985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH2)) = N3.frac (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729) (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729 : Int) * 5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 = (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729 : Int) * 5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH2)) = q11EdgeS004G030082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 1 4 q11EdgeS004G030082E2LogH2 q11EdgeS004G030082E2LogH1 q11EdgeS004G030082E2LogH2_exact hBridge32
theorem q11EdgeS004G030082E2LogH0_exact : hsum (q11EdgeS004G030082E2LogY ^ 2) 0 6 = q11EdgeS004G030082E2LogH0 := by
  have hBridge1 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt2 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge6 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge8 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G030082E2LogH0 = N3.frac (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348) (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G030082E2LogH1 = N3.frac (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729) (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955) := rfl
  have hInt19 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1156496541096850266681 : Int) * (1932411355799592845265027239849562483649236027792857144765162805107057477397078585528681440617729 : Int) * (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) = (744942349652834656634645191403977943001956666765873454593899461235203782696969204370064977701355852224503773008862483 : Int) * 265996528246017867684409 * 5782103448956806874603305552220302016573988919828215209382900929410621143057934987799620501889955 := rfl
  have hBridge23 : ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH1) = N3.frac (744942349652834656634645191403977943001956666765873454593899461235203782696969204370064977701355852224503773008862483) (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 + (744942349652834656634645191403977943001956666765873454593899461235203782696969204370064977701355852224503773008862483 : Int) * 1) * (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) = (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348 : Int) * 1 * 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH1)) = N3.frac (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348) (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348 : Int) * 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 = (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348 : Int) * 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G030082E2LogY ^ 2) * q11EdgeS004G030082E2LogH1)) = q11EdgeS004G030082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 0 5 q11EdgeS004G030082E2LogH1 q11EdgeS004G030082E2LogH0 q11EdgeS004G030082E2LogH1_exact hBridge32
theorem q11EdgeS004G030082E2LogP0_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G030082E2LogP0 := by
  have hBridge1 : q11EdgeS004G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G030082E2LogP1_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G030082E2LogP1 := by
  have hBridge1 : q11EdgeS004G030082E2LogP1 = N3.frac (1156496541096850266681) (265996528246017867684409) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1156496541096850266681 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 1 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP0 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1156496541096850266681 : Int) * 265996528246017867684409 = (1156496541096850266681 : Int) * 265996528246017867684409 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP0 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 0 q11EdgeS004G030082E2LogP0 q11EdgeS004G030082E2LogP1 q11EdgeS004G030082E2LogP0_exact hBridge19
theorem q11EdgeS004G030082E2LogP2_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G030082E2LogP2 := by
  have hBridge1 : q11EdgeS004G030082E2LogP2 = N3.frac (1337484249568978677832388074998180818755761) (70754153038934581320557178683887374139621679281) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP1 = N3.frac (1156496541096850266681) (265996528246017867684409) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70754153038934581320557178683887374139621679281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1156496541096850266681 : Int) * (1156496541096850266681 : Int) * (70754153038934581320557178683887374139621679281 : Int) = (1337484249568978677832388074998180818755761 : Int) * 265996528246017867684409 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP1 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (1337484249568978677832388074998180818755761) (70754153038934581320557178683887374139621679281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70754153038934581320557178683887374139621679281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70754153038934581320557178683887374139621679281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1337484249568978677832388074998180818755761 : Int) * 70754153038934581320557178683887374139621679281 = (1337484249568978677832388074998180818755761 : Int) * 70754153038934581320557178683887374139621679281 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP1 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 1 q11EdgeS004G030082E2LogP1 q11EdgeS004G030082E2LogP2 q11EdgeS004G030082E2LogP1_exact hBridge19
theorem q11EdgeS004G030082E2LogP3_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G030082E2LogP3 := by
  have hBridge1 : q11EdgeS004G030082E2LogP3 = N3.frac (1546795908398040288068302930757914266266243561209055379455099241) (18820359067344033310856897331635349282545411082196895939194047522029929) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP2 = N3.frac (1337484249568978677832388074998180818755761) (70754153038934581320557178683887374139621679281) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (70754153038934581320557178683887374139621679281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18820359067344033310856897331635349282545411082196895939194047522029929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1337484249568978677832388074998180818755761 : Int) * (1156496541096850266681 : Int) * (18820359067344033310856897331635349282545411082196895939194047522029929 : Int) = (1546795908398040288068302930757914266266243561209055379455099241 : Int) * 70754153038934581320557178683887374139621679281 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP2 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (1546795908398040288068302930757914266266243561209055379455099241) (18820359067344033310856897331635349282545411082196895939194047522029929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18820359067344033310856897331635349282545411082196895939194047522029929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18820359067344033310856897331635349282545411082196895939194047522029929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1546795908398040288068302930757914266266243561209055379455099241 : Int) * 18820359067344033310856897331635349282545411082196895939194047522029929 = (1546795908398040288068302930757914266266243561209055379455099241 : Int) * 18820359067344033310856897331635349282545411082196895939194047522029929 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP2 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 2 q11EdgeS004G030082E2LogP2 q11EdgeS004G030082E2LogP3 q11EdgeS004G030082E2LogP2_exact hBridge19
theorem q11EdgeS004G030082E2LogP4_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G030082E2LogP4 := by
  have hBridge1 : q11EdgeS004G030082E2LogP4 = N3.frac (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121) (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP3 = N3.frac (1546795908398040288068302930757914266266243561209055379455099241) (18820359067344033310856897331635349282545411082196895939194047522029929) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (18820359067344033310856897331635349282545411082196895939194047522029929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1546795908398040288068302930757914266266243561209055379455099241 : Int) * (1156496541096850266681 : Int) * (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 : Int) = (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121 : Int) * 18820359067344033310856897331635349282545411082196895939194047522029929 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP3 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121) (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121 : Int) * 5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 = (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121 : Int) * 5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP3 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 3 q11EdgeS004G030082E2LogP3 q11EdgeS004G030082E2LogP4 q11EdgeS004G030082E2LogP3_exact hBridge19
theorem q11EdgeS004G030082E2LogP5_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G030082E2LogP5 := by
  have hBridge1 : q11EdgeS004G030082E2LogP5 = N3.frac (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401) (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP4 = N3.frac (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121) (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1788864117845094040559065760558887558498461537741014455268460897320549390956170689121 : Int) * (1156496541096850266681 : Int) * (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 : Int) = (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401 : Int) * 5006150172256975649007190954303291789241548848336117064400780025463741249400809513246424676961 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP4 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401) (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401 : Int) * 1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 = (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401 : Int) * 1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP4 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 4 q11EdgeS004G030082E2LogP4 q11EdgeS004G030082E2LogP5 q11EdgeS004G030082E2LogP4_exact hBridge19
theorem q11EdgeS004G030082E2LogP6_exact : (q11EdgeS004G030082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G030082E2LogP6 := by
  have hBridge1 : q11EdgeS004G030082E2LogP6 = N3.frac (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081) (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041) := rfl
  have hBridge2 : q11EdgeS004G030082E2LogP5 = N3.frac (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401) (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049) := rfl
  have hBridge3 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hInt4 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge8 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge10 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge9.trans hBridge8
  have hInt11 : (1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2068815164780119598595642427153557037453750273864293159207412850449197922214383851429560091284924395477401 : Int) * (1156496541096850266681 : Int) * (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 : Int) = (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081 : Int) * 1331618565698559837103057399161596508109912617911386741759137112252161841161266175378034841768499873961581528921201049 * 265996528246017867684409 := rfl
  have hBridge15 : (q11EdgeS004G030082E2LogP5 * (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081) (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081 : Int) * 354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 = (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081 : Int) * 354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 := rfl
  have hBridge19 : (q11EdgeS004G030082E2LogP5 * (q11EdgeS004G030082E2LogY ^ 2)) = q11EdgeS004G030082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2LogY ^ 2) 5 q11EdgeS004G030082E2LogP5 q11EdgeS004G030082E2LogP6 q11EdgeS004G030082E2LogP5_exact hBridge19
def q11EdgeS004G030082E2LogPositive : QI := ⟨((-145209357211 : Rat) / 1099511627776), ((-145209357209 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082E2LogPositive_exact : logPos q11EdgeS004G030082E2LogArgument q11EdgeS004G030082E2LogK = q11EdgeS004G030082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G030082E2LogArgument q11EdgeS004G030082E2LogK q11EdgeS004G030082E2LogDown q11EdgeS004G030082E2LogUp q11EdgeS004G030082E2LogY q11EdgeS004G030082E2LogH0 q11EdgeS004G030082E2LogP6 q11EdgeS004G030082E2LogPositive
    q11EdgeS004G030082E2LogDown_exact q11EdgeS004G030082E2LogUp_exact q11EdgeS004G030082E2LogY_exact q11EdgeS004G030082E2LogH0_exact q11EdgeS004G030082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2LogDown = N3.frac (240870605653) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G030082E2LogUp = N3.frac (963482422613) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082E2LogY = N3.frac (-34007301291) (515748512597) := rfl
  have hBridge7 : q11EdgeS004G030082E2LogH0 = N3.frac (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348) (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865) := rfl
  have hBridge8 : q11EdgeS004G030082E2LogP6 = N3.frac (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081) (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (240870605653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240870605652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G030082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (515748512597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515748512596 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34007301291 : Int) * 1 < (0 : Int) * 515748512597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34007301290 rfl
  have hBridge16 : q11EdgeS004G030082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G030082E2LogY) = N3.frac (34007301291) (515748512597) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34007301291) (515748512597))
  have hInt18 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34007301291 : Int) * (513418090143598371941311743868618633565318314562649769031861687678317512629784446724913479058573807327433392407671266348 : Int) * (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) = (-17459963679763147289505269043496735791632505451652343590778081791516285939962777420159870878251938502545010865341908654379945255268 : Int) * 515748512597 * 512673147793945537284677098677214655622316357895883895577267788217082308847087477520543414080872451475208888634662403865 := rfl
  have hBridge22 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0) = N3.frac (-17459963679763147289505269043496735791632505451652343590778081791516285939962777420159870878251938502545010865341908654379945255268) (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17459963679763147289505269043496735791632505451652343590778081791516285939962777420159870878251938502545010865341908654379945255268 : Int) * (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) = (-34919927359526294579010538086993471583265010903304687181556163583032571879925554840319741756503877005090021730683817308759890510536 : Int) * 1 * 264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) = N3.frac (-34919927359526294579010538086993471583265010903304687181556163583032571879925554840319741756503877005090021730683817308759890510536) (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182681174032862367289932688706279222098435199859612425552192811341265467561247089193373436034373511904364959266087063098088967148166952350222483860781477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34007301291 : Int) * (2392577582236918641764820466526995831815809754016997761260668839976249618423393174033558320787712086743589931826849997158776081 : Int) * (182681174032862367289932688706279222098435199859612425552192811341265467561247089193373436034373511904364959266087063098088967148166952350222483860781477 : Int) = (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 515748512597 * 354205915423758771371789633388842062166330571490457493307105630266798338900429984895073696406543418490092586883705422553922617780572771745041 := rfl
  have hBridge32 : ((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) = N3.frac (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571) (182681174032862367289932688706279222098435199859612425552192811341265467561247089193373436034373511904364959266087063098088967148166952350222483860781477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (515748512597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34007301291 : Int) * (-34007301291 : Int) * (265996528246017867684409 : Int) = (1156496541096850266681 : Int) * 515748512597 * 515748512597 := rfl
  have hBridge37 : (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) = N3.frac (1156496541096850266681) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G030082E2LogY ^ 2) = (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogY) := pow_two q11EdgeS004G030082E2LogY
  have hBridge39 : (q11EdgeS004G030082E2LogY ^ 2) = N3.frac (1156496541096850266681) (265996528246017867684409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 265996528246017867684409 - (1156496541096850266681 : Int) * 1) * (265996528246017867684409 : Int) = (264840031704921017417728 : Int) * 1 * 265996528246017867684409 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2)) = N3.frac (264840031704921017417728) (265996528246017867684409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (182681174032862367289932688706279222098435199859612425552192811341265467561247089193373436034373511904364959266087063098088967148166952350222483860781477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (265996528246017867684409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (181886914997657535013729478962008920704419275067464194786123711196861343031660066979952222757534345849190286176510338717029931788583701443072202515677184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (264840031704921017417728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 265996528246017867684409 * (181886914997657535013729478962008920704419275067464194786123711196861343031660066979952222757534345849190286176510338717029931788583701443072202515677184 : Int) = (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 182681174032862367289932688706279222098435199859612425552192811341265467561247089193373436034373511904364959266087063098088967148166952350222483860781477 * (264840031704921017417728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))) = N3.frac (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571) (181886914997657535013729478962008920704419275067464194786123711196861343031660066979952222757534345849190286176510338717029931788583701443072202515677184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (181886914997657535013729478962008920704419275067464194786123711196861343031660066979952222757534345849190286176510338717029931788583701443072202515677184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * (90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 : Int) = (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 1 * 181886914997657535013729478962008920704419275067464194786123711196861343031660066979952222757534345849190286176510338717029931788583701443072202515677184 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2)))) = N3.frac (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571) (90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G030082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G030082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G030082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G030082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((963482422613 : Int) * 274877906944 - (240870605653 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (963482422612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (240870605653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (963482422612 : Int) = (1 : Int) * 1099511627776 * (240870605653 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) / q11EdgeS004G030082E2LogDown) = N3.frac (1) (963482422612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34919927359526294579010538086993471583265010903304687181556163583032571879925554840319741756503877005090021730683817308759890510536 : Int) * 90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 - (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405) * (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) = (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939 : Int) * 264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 * 90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) = N3.frac (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939) (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G030082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939 : Int) * 1 + (0 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) * (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) = (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogK : Rat) * L2.lo)) = N3.frac (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939) (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34919927359526294579010538086993471583265010903304687181556163583032571879925554840319741756503877005090021730683817308759890510536 : Int) * 90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 + (81365106701223221993950745569706727637661405921992640402464053229247786057948116071912015559847753384451589874589837896840992151371220571 : Int) * 264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405) * (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) = (-4624097334515210036459277271661495856368511204752825460166916140371701177957501657871485012620056500952705928753346814027041870220047081650690661228671269 : Int) * 264410413423149362696598219802202854852099244984584435732581928458120203335007940446764939323374232716412042733200552930610253987405 * 90943457498828767506864739481004460352209637533732097393061855598430671515830033489976111378767172924595143088255169358514965894291850721536101257838592 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) = N3.frac (-4624097334515210036459277271661495856368511204752825460166916140371701177957501657871485012620056500952705928753346814027041870220047081650690661228671269) (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963482422612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4624097334515210036459277271661495856368511204752825460166916140371701177957501657871485012620056500952705928753346814027041870220047081650690661228671269 : Int) * 963482422612 + (1 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) * (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) = (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 * 963482422612 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) / q11EdgeS004G030082E2LogDown)) = N3.frac (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109) (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G030082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109 : Int) * 1 + (0 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) * (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Int) = (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) / q11EdgeS004G030082E2LogDown)) + ((q11EdgeS004G030082E2LogK : Rat) * L2.hi)) = N3.frac (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109) (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-145209357211 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 ≤ (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23516638619293414732347863217684540982926405599670356376188723118891567227841739783190684568713070926612992013807382597303995830203480339387076558723219456 rfl
  have hInt115 : (-4624097334515272687591437213542431198442599878933106459449476074704811075278488178666749632669431873204687011523452841751245304395227649214647217068510939 : Int) * 1099511627776 < ((-145209357211 : Int)+1) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11496592517755660757795061482502176252674304850816501120140091286504241305752823110450118312112290649356138075170857605724266039098882188404322425544638463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogK : Rat) * L2.lo))) = N3.frac (-145209357211) 1099511627776 := root129_rdn_cert (-145209357211 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-145209357209 : Int)-1) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 < (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28528865100825500122906479759119267525145100668622164906937151396644768250085240294633012550026171646912793265189033743997237789966349847533252921173999615 rfl
  have hInt119 : (-4624097334478869745951300762154131641184438217541702222593953510751795476057718042544741677064243027564119794420992159115053043716172265708349602959651109 : Int) * 1099511627776 ≤ (-145209357209 : Int) * 35013231137049075490142924700186717235600710450486857496328814405395808533594562893640802880825361575969130088978240203028261869302362527791398984267857920 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6484366036223575367236444941067449710455609781864692589391663008751040283509322599007790330799189929056336823789206459031024079336012680258146063093858304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) / q11EdgeS004G030082E2LogDown)) + ((q11EdgeS004G030082E2LogK : Rat) * L2.hi))) = N3.frac (-145209357209) 1099511627776 := root129_rup_cert (-145209357209 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G030082E2LogPositive.lo = N3.frac (-145209357211) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G030082E2LogPositive.hi = N3.frac (-145209357209) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-145209357211 : Int) * 1099511627776 = (-145209357211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogK : Rat) * L2.lo))) = q11EdgeS004G030082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-145209357209 : Int) * 1099511627776 = (-145209357209 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G030082E2LogY * q11EdgeS004G030082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G030082E2LogY) * q11EdgeS004G030082E2LogP6) / ((1 : Rat) - (q11EdgeS004G030082E2LogY ^ 2))))) + ((q11EdgeS004G030082E2LogUp - q11EdgeS004G030082E2LogDown) / q11EdgeS004G030082E2LogDown)) + ((q11EdgeS004G030082E2LogK : Rat) * L2.hi))) = q11EdgeS004G030082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G030082E2LogValue : QI := ⟨((-145209357211 : Rat) / 1099511627776), ((-145209357209 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G030082E2LogValue_exact : logI q11EdgeS004G030082E2LogArgument = q11EdgeS004G030082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G030082E2LogArgument q11EdgeS004G030082E2LogK q11EdgeS004G030082E2LogPositive q11EdgeS004G030082E2LogValue q11EdgeS004G030082E2LogK_exact q11EdgeS004G030082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2LogArgument = N3.frac (34845629600593162422449326191419463857135201) (39765307621447192390648531926018780025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39765307621447192390648531926018780025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39765307621447192390648531926018780024999999 rfl
  have hInt7 : (0 : Int) * 39765307621447192390648531926018780025000000 < (34845629600593162422449326191419463857135201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34845629600593162422449326191419463857135200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G030082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082E2LogPositive.lo = N3.frac (-145209357211) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G030082E2LogPositive.hi = N3.frac (-145209357209) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G030082E2LogValue.lo = N3.frac (-145209357211) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G030082E2LogValue.hi = N3.frac (-145209357209) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-145209357211 : Int) * 1099511627776 = (-145209357211 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G030082E2LogPositive.lo = q11EdgeS004G030082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-145209357209 : Int) * 1099511627776 = (-145209357209 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G030082E2LogPositive.hi = q11EdgeS004G030082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G030082E2AtanMagnitude : Rat := ((776105215142568406351 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082E2AtanReduced : Rat := ((776105215142568406351 : Rat) / 5851776678550000000000)
def q11EdgeS004G030082E2AtanRatio : Rat := ((-2747355817979726374596 : Rat) / 24183211929342568406351)
def q11EdgeS004G030082E2AtanDown : Rat := ((-31227754985 : Rat) / 274877906944)
def q11EdgeS004G030082E2AtanUp : Rat := ((-124911019939 : Rat) / 1099511627776)
def q11EdgeS004G030082E2AtanIndex : Nat := 1
theorem q11EdgeS004G030082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G030082E2AtanArgument = q11EdgeS004G030082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G030082E2AtanArgument = N3.frac (-776105215142568406351) (5851776678550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-776105215142568406351 : Int) * 1 < (0 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776105215142568406350 rfl
  have hBridge6 : q11EdgeS004G030082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G030082E2AtanArgument) = N3.frac (776105215142568406351) (5851776678550000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-776105215142568406351) (5851776678550000000000))
  have hBridge8 : q11EdgeS004G030082E2AtanMagnitude = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (776105215142568406351 : Int) * 5851776678550000000000 = (776105215142568406351 : Int) * 5851776678550000000000 := rfl
  have hBridge12 : (-q11EdgeS004G030082E2AtanArgument) = q11EdgeS004G030082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G030082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G030082E2AtanMagnitude = q11EdgeS004G030082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G030082E2AtanMagnitude = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (776105215142568406351 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075671463407431593649 rfl
  have hBridge6 : q11EdgeS004G030082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G030082E2AtanReduced = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hInt8 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (776105215142568406351 : Int) * 5851776678550000000000 = (776105215142568406351 : Int) * 5851776678550000000000 := rfl
  have hBridge11 : q11EdgeS004G030082E2AtanMagnitude = q11EdgeS004G030082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G030082E2AtanIndex_exact : atIdx q11EdgeS004G030082E2AtanReduced = q11EdgeS004G030082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G030082E2AtanReduced = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt12 : (1 : Int) * 5851776678550000000000 ≤ (776105215142568406351 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357065042590547250808 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G030082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (776105215142568406351 : Int) * 8 < (3 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11346488314509452749191 rfl
  have hBridge25 : q11EdgeS004G030082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G030082E2AtanIndex]
theorem q11EdgeS004G030082E2AtanRatio_exact : (q11EdgeS004G030082E2AtanReduced - (q11EdgeS004G030082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G030082E2AtanReduced * ((q11EdgeS004G030082E2AtanIndex : Rat) / 4)) = q11EdgeS004G030082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G030082E2AtanReduced = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G030082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G030082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G030082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((776105215142568406351 : Int) * 4 - (1 : Int) * 5851776678550000000000) * (5851776678550000000000 : Int) = (-686838954494931593649 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G030082E2AtanReduced - ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-686838954494931593649) (5851776678550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (776105215142568406351 : Int) * (1 : Int) * (23407106714200000000000 : Int) = (776105215142568406351 : Int) * 5851776678550000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G030082E2AtanReduced * ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (776105215142568406351) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23407106714200000000000 + (776105215142568406351 : Int) * 1) * (23407106714200000000000 : Int) = (24183211929342568406351 : Int) * 1 * 23407106714200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G030082E2AtanReduced * ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24183211929342568406351) (23407106714200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5851776678550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23407106714200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24183211929342568406351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24183211929342568406351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-686838954494931593649 : Int) * 23407106714200000000000 * (24183211929342568406351 : Int) = (-2747355817979726374596 : Int) * 5851776678550000000000 * (24183211929342568406351 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G030082E2AtanReduced - ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082E2AtanReduced * ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2747355817979726374596) (24183211929342568406351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G030082E2AtanRatio = N3.frac (-2747355817979726374596) (24183211929342568406351) := rfl
  have hInt35 : (24183211929342568406351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24183211929342568406351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2747355817979726374596 : Int) * 24183211929342568406351 = (-2747355817979726374596 : Int) * 24183211929342568406351 := rfl
  have hBridge38 : ((q11EdgeS004G030082E2AtanReduced - ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G030082E2AtanReduced * ((q11EdgeS004G030082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G030082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G030082E2AtanDown_exact : rdn q11EdgeS004G030082E2AtanRatio = q11EdgeS004G030082E2AtanDown := by
  have hBridge1 : q11EdgeS004G030082E2AtanRatio = N3.frac (-2747355817979726374596) (24183211929342568406351) := rfl
  have hInt2 : 0 < (24183211929342568406351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124911019940 : Int) * 24183211929342568406351 ≤ (-2747355817979726374596 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12602519397396689260444 rfl
  have hInt4 : (-2747355817979726374596 : Int) * 1099511627776 < ((-124911019940 : Int)+1) * 24183211929342568406351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11580692531945879145906 rfl
  have hBridge5 : (rdn q11EdgeS004G030082E2AtanRatio) = N3.frac (-124911019940) 1099511627776 := root129_rdn_cert (-124911019940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124911019940 : Int) * 274877906944 = (-31227754985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G030082E2AtanRatio) = q11EdgeS004G030082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G030082E2AtanUp_exact : rup q11EdgeS004G030082E2AtanRatio = q11EdgeS004G030082E2AtanUp := by
  have hBridge1 : q11EdgeS004G030082E2AtanRatio = N3.frac (-2747355817979726374596) (24183211929342568406351) := rfl
  have hInt2 : 0 < (24183211929342568406351 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124911019939 : Int)-1) * 24183211929342568406351 < (-2747355817979726374596 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12602519397396689260443 rfl
  have hInt4 : (-2747355817979726374596 : Int) * 1099511627776 ≤ (-124911019939 : Int) * 24183211929342568406351 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11580692531945879145907 rfl
  have hBridge5 : (rup q11EdgeS004G030082E2AtanRatio) = N3.frac (-124911019939) 1099511627776 := root129_rup_cert (-124911019939 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G030082E2AtanUp = N3.frac (-124911019939) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124911019939 : Int) * 1099511627776 = (-124911019939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G030082E2AtanRatio) = q11EdgeS004G030082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G030082E2AtanH0 : Rat := ((242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G030082E2AtanH1 : Rat := ((1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G030082E2AtanH2 : Rat := ((42314781447950629583817508447469250976750251602665873304351776505874019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G030082E2AtanH3 : Rat := ((559576485630405424510750549511859509906617621279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G030082E2AtanH4 : Rat := ((822359946852428826458471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G030082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G030082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G030082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G030082E2AtanP1 : Rat := ((975172681403192350225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G030082E2AtanP2 : Rat := ((950961758555092091417772477729959057550625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G030082E2AtanP3 : Rat := ((927351928002064347395692858635979205802139939782487525667640625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G030082E2AtanP4 : Rat := ((904328266234193266521210485686752106898012704346460675909610543996446660824437890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G030082E2AtanP5 : Rat := ((881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G030082E2AtanP6 : Rat := ((859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G030082E2AtanH6_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 6 0 = q11EdgeS004G030082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G030082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G030082E2AtanH5_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 5 1 = q11EdgeS004G030082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-975172681403192350225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH6)) = q11EdgeS004G030082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 5 0 q11EdgeS004G030082E2AtanH6 q11EdgeS004G030082E2AtanH5 q11EdgeS004G030082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a2effb80ac45ced9 : q11EdgeS004G030082E2AtanH4 = N3.frac (822359946852428826458471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanH4_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 4 2 = q11EdgeS004G030082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH4 = N3.frac (822359946852428826458471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2effb80ac45ced9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-975172681403192350225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-975172681403192350225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH5) = N3.frac (-975172681403192350225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-975172681403192350225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822359946852428826458471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH5)) = N3.frac (822359946852428826458471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822359946852428826458471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822359946852428826458471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH5)) = q11EdgeS004G030082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 4 1 q11EdgeS004G030082E2AtanH5 q11EdgeS004G030082E2AtanH4 q11EdgeS004G030082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_989253a09a835c68 : q11EdgeS004G030082E2AtanH3 = N3.frac (559576485630405424510750549511859509906617621279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanH3_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 3 3 = q11EdgeS004G030082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH3 = N3.frac (559576485630405424510750549511859509906617621279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989253a09a835c68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH4 = N3.frac (822359946852428826458471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a2effb80ac45ced9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-975172681403192350225 : Int) * (822359946852428826458471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-801942954450669769761527770020080585850005975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH4) = N3.frac (-801942954450669769761527770020080585850005975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-801942954450669769761527770020080585850005975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559576485630405424510750549511859509906617621279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH4)) = N3.frac (559576485630405424510750549511859509906617621279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559576485630405424510750549511859509906617621279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559576485630405424510750549511859509906617621279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH4)) = q11EdgeS004G030082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 3 2 q11EdgeS004G030082E2AtanH4 q11EdgeS004G030082E2AtanH3 q11EdgeS004G030082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b9917eeee1ee1410 : q11EdgeS004G030082E2AtanH2 = N3.frac (42314781447950629583817508447469250976750251602665873304351776505874019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanH2_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 2 4 = q11EdgeS004G030082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH2 = N3.frac (42314781447950629583817508447469250976750251602665873304351776505874019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9917eeee1ee1410
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH3 = N3.frac (559576485630405424510750549511859509906617621279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_989253a09a835c68
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-975172681403192350225 : Int) * (559576485630405424510750549511859509906617621279 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-77954814563196770187008690073968802058197032527678701143268425776825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH3) = N3.frac (-77954814563196770187008690073968802058197032527678701143268425776825) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-77954814563196770187008690073968802058197032527678701143268425776825 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42314781447950629583817508447469250976750251602665873304351776505874019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH3)) = N3.frac (42314781447950629583817508447469250976750251602665873304351776505874019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42314781447950629583817508447469250976750251602665873304351776505874019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42314781447950629583817508447469250976750251602665873304351776505874019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH3)) = q11EdgeS004G030082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 2 3 q11EdgeS004G030082E2AtanH3 q11EdgeS004G030082E2AtanH2 q11EdgeS004G030082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7437786cabfa17ab : q11EdgeS004G030082E2AtanH1 = N3.frac (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanH1_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 1 5 = q11EdgeS004G030082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH1 = N3.frac (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7437786cabfa17ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH2 = N3.frac (42314781447950629583817508447469250976750251602665873304351776505874019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b9917eeee1ee1410
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-975172681403192350225 : Int) * (42314781447950629583817508447469250976750251602665873304351776505874019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-8252843777517614717629135355825306399699665955506507438789995439065931769206444647675260855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH2) = N3.frac (-8252843777517614717629135355825306399699665955506507438789995439065931769206444647675260855) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-8252843777517614717629135355825306399699665955506507438789995439065931769206444647675260855 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH2)) = N3.frac (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH2)) = q11EdgeS004G030082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 1 4 q11EdgeS004G030082E2AtanH2 q11EdgeS004G030082E2AtanH1 q11EdgeS004G030082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_160412ab9ebcde1a : q11EdgeS004G030082E2AtanH0 = N3.frac (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanH0_exact : hsum (-q11EdgeS004G030082E2AtanDown ^ 2) 0 6 = q11EdgeS004G030082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge8 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (-975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G030082E2AtanH0 = N3.frac (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_160412ab9ebcde1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G030082E2AtanH1 = N3.frac (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7437786cabfa17ab
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-975172681403192350225 : Int) * (1067302151727091038832110188124326362635475645900107832897092161820047394505835336217158553673 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-1040803901167104211624029379789868946316229041968537864226571723272851616539971037475118406673631025539878676126425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH1) = N3.frac (-1040803901167104211624029379789868946316229041968537864226571723272851616539971037475118406673631025539878676126425) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-1040803901167104211624029379789868946316229041968537864226571723272851616539971037475118406673631025539878676126425 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH1)) = N3.frac (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G030082E2AtanDown ^ 2)) * q11EdgeS004G030082E2AtanH1)) = q11EdgeS004G030082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G030082E2AtanDown ^ 2) 0 5 q11EdgeS004G030082E2AtanH1 q11EdgeS004G030082E2AtanH0 q11EdgeS004G030082E2AtanH1_exact hBridge33
theorem q11EdgeS004G030082E2AtanP0_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G030082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G030082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d3b187d0fc2aa410 : q11EdgeS004G030082E2AtanP1 = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP1_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G030082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP1 = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3b187d0fc2aa410
  have hBridge2 : q11EdgeS004G030082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP0 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (975172681403192350225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (975172681403192350225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP0 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 0 q11EdgeS004G030082E2AtanP0 q11EdgeS004G030082E2AtanP1 q11EdgeS004G030082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06344b58d262fb5a : q11EdgeS004G030082E2AtanP2 = N3.frac (950961758555092091417772477729959057550625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP2_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G030082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP2 = N3.frac (950961758555092091417772477729959057550625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_06344b58d262fb5a
  have hBridge2 : q11EdgeS004G030082E2AtanP1 = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3b187d0fc2aa410
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (975172681403192350225 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (950961758555092091417772477729959057550625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP1 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (950961758555092091417772477729959057550625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (950961758555092091417772477729959057550625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (950961758555092091417772477729959057550625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP1 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 1 q11EdgeS004G030082E2AtanP1 q11EdgeS004G030082E2AtanP2 q11EdgeS004G030082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_884072d4c33957c2 : q11EdgeS004G030082E2AtanP3 = N3.frac (927351928002064347395692858635979205802139939782487525667640625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP3_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G030082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP3 = N3.frac (927351928002064347395692858635979205802139939782487525667640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_884072d4c33957c2
  have hBridge2 : q11EdgeS004G030082E2AtanP2 = N3.frac (950961758555092091417772477729959057550625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_06344b58d262fb5a
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (950961758555092091417772477729959057550625 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (927351928002064347395692858635979205802139939782487525667640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP2 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (927351928002064347395692858635979205802139939782487525667640625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (927351928002064347395692858635979205802139939782487525667640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (927351928002064347395692858635979205802139939782487525667640625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP2 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 2 q11EdgeS004G030082E2AtanP2 q11EdgeS004G030082E2AtanP3 q11EdgeS004G030082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_07ccddaf4270dba3 : q11EdgeS004G030082E2AtanP4 = N3.frac (904328266234193266521210485686752106898012704346460675909610543996446660824437890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP4_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G030082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP4 = N3.frac (904328266234193266521210485686752106898012704346460675909610543996446660824437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07ccddaf4270dba3
  have hBridge2 : q11EdgeS004G030082E2AtanP3 = N3.frac (927351928002064347395692858635979205802139939782487525667640625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_884072d4c33957c2
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (927351928002064347395692858635979205802139939782487525667640625 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (904328266234193266521210485686752106898012704346460675909610543996446660824437890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP3 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (904328266234193266521210485686752106898012704346460675909610543996446660824437890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (904328266234193266521210485686752106898012704346460675909610543996446660824437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (904328266234193266521210485686752106898012704346460675909610543996446660824437890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP3 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 3 q11EdgeS004G030082E2AtanP3 q11EdgeS004G030082E2AtanP4 q11EdgeS004G030082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f288d959cb1d83c : q11EdgeS004G030082E2AtanP5 = N3.frac (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP5_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G030082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP5 = N3.frac (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f288d959cb1d83c
  have hBridge2 : q11EdgeS004G030082E2AtanP4 = N3.frac (904328266234193266521210485686752106898012704346460675909610543996446660824437890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_07ccddaf4270dba3
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (904328266234193266521210485686752106898012704346460675909610543996446660824437890625 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP4 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP4 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 4 q11EdgeS004G030082E2AtanP4 q11EdgeS004G030082E2AtanP5 q11EdgeS004G030082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c8e8b3cf5b92359f : q11EdgeS004G030082E2AtanP6 = N3.frac (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanP6_exact : (q11EdgeS004G030082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G030082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G030082E2AtanP6 = N3.frac (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c8e8b3cf5b92359f
  have hBridge2 : q11EdgeS004G030082E2AtanP5 = N3.frac (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f288d959cb1d83c
  have hBridge3 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31227754985 : Int) * (-31227754985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (975172681403192350225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G030082E2AtanDown ^ 2) = (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanDown) := pow_two q11EdgeS004G030082E2AtanDown
  have hBridge10 : (q11EdgeS004G030082E2AtanDown ^ 2) = N3.frac (975172681403192350225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881876220252298260623500266078018843802088947596778586835204580435421259608032861345424564860635244140625 : Int) * (975172681403192350225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G030082E2AtanP5 * (q11EdgeS004G030082E2AtanDown ^ 2)) = N3.frac (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G030082E2AtanP5 * (q11EdgeS004G030082E2AtanDown ^ 2)) = q11EdgeS004G030082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G030082E2AtanDown ^ 2) 5 q11EdgeS004G030082E2AtanP5 q11EdgeS004G030082E2AtanP6 q11EdgeS004G030082E2AtanP5_exact hBridge19
def q11EdgeS004G030082E2AtanSeries : QI := ⟨((-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395 : Rat) / (1287 * 2 ^ 494)), ((-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G030082E2AtanShifted : QI := ⟨((4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Rat) / (613689422607421875 * 2 ^ 494)), ((4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G030082E2AtanPositive : QI := ⟨((4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Rat) / (613689422607421875 * 2 ^ 494)), ((4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G030082E2AtanValue : QI := ⟨((-144979125179 : Rat) / 1099511627776), ((-144979125177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_87601f907d20bb2c : q11EdgeS004G030082E2AtanSeries.lo = N3.frac (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59e7ee07e9cb4ed8 : q11EdgeS004G030082E2AtanSeries.hi = N3.frac (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanSeries_exact : atser q11EdgeS004G030082E2AtanRatio = q11EdgeS004G030082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G030082E2AtanRatio q11EdgeS004G030082E2AtanDown q11EdgeS004G030082E2AtanUp q11EdgeS004G030082E2AtanH0 q11EdgeS004G030082E2AtanP6 q11EdgeS004G030082E2AtanSeries
    q11EdgeS004G030082E2AtanDown_exact q11EdgeS004G030082E2AtanUp_exact q11EdgeS004G030082E2AtanH0_exact q11EdgeS004G030082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2AtanDown = N3.frac (-31227754985) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G030082E2AtanUp = N3.frac (-124911019939) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G030082E2AtanH0 = N3.frac (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_160412ab9ebcde1a
  have hBridge7 : q11EdgeS004G030082E2AtanP6 = N3.frac (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c8e8b3cf5b92359f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31227754985 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31227754984 rfl
  have hBridge11 : q11EdgeS004G030082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-31227754985 : Int) * (242759109439023735914352531239848741472614657694036413393703493715497551844599019620650654045426784501951132013896999 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-7580821989938634022732745790472554767167418617789014213126745043486044846370472980284886270810586686183325204973365099798790015 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) = N3.frac (-7580821989938634022732745790472554767167418617789014213126745043486044846370472980284886270810586686183325204973365099798790015) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G030082E2AtanDown) = N3.frac (31227754985) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31227754985) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31227754985 : Int) * (859981598369145937074919364233983637224912573272820499033519779951730276650804966033611571653297348248310295937150254150390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) = N3.frac (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat)) = N3.frac (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-7580821989938634022732745790472554767167418617789014213126745043486044846370472980284886270810586686183325204973365099798790015 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) - (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat))) = N3.frac (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-7580821989938634022732745790472554767167418617789014213126745043486044846370472980284886270810586686183325204973365099798790015 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (26855294645480364906683809494930813233758695176209498103704184990483748206057603882318869434249940958448452861778169095738877779541015625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-7446279292997914723721985979041266323772482717130462344101924835782788666262153086805934403103175790259358317197455715984941690340086913652781896904645 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) + (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat))) = N3.frac (-7446279292997914723721985979041266323772482717130462344101924835782788666262153086805934403103175790259358317197455715984941690340086913652781896904645) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-124911019939 : Int) * 274877906944 - (-31227754985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G030082E2AtanUp - q11EdgeS004G030082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-7446279292997914723721985979041266323772482717130462344101924835782788666262153086805934403103175790259358317197455715984941690340086913652781896904645 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) + (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G030082E2AtanUp - q11EdgeS004G030082E2AtanDown)) = N3.frac (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G030082E2AtanSeries.lo = N3.frac (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87601f907d20bb2c
  have hBridge53 : q11EdgeS004G030082E2AtanSeries.hi = N3.frac (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59e7ee07e9cb4ed8
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) - (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat))) = q11EdgeS004G030082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G030082E2AtanDown * q11EdgeS004G030082E2AtanH0) + (((-q11EdgeS004G030082E2AtanDown) * q11EdgeS004G030082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G030082E2AtanUp - q11EdgeS004G030082E2AtanDown)) = q11EdgeS004G030082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b0e599318e671aab : q11EdgeS004G030082E2AtanShifted.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1310e26e3246bb89 : q11EdgeS004G030082E2AtanShifted.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanShifted_exact : atanS q11EdgeS004G030082E2AtanReduced = q11EdgeS004G030082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G030082E2AtanReduced q11EdgeS004G030082E2AtanRatio q11EdgeS004G030082E2AtanIndex q11EdgeS004G030082E2AtanSeries q11EdgeS004G030082E2AtanShifted
    q11EdgeS004G030082E2AtanIndex_exact q11EdgeS004G030082E2AtanRatio_exact q11EdgeS004G030082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G030082E2AtanSeries.lo = N3.frac (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87601f907d20bb2c
  have hBridge9 : q11EdgeS004G030082E2AtanSeries.hi = N3.frac (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_59e7ee07e9cb4ed8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-7446279293003232072061791091292789718052479018150746565746814316407322094890268868950733808671874926407339805507228509651573767821043211453131017998395 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G030082E2AtanSeries.lo) = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-7446279292938046471679205430680499620364363559644821612504831821793522881536042189922610042954644085794167039829346828605276757796057535585836164919237 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G030082E2AtanSeries.hi) = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G030082E2AtanShifted.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e599318e671aab
  have hBridge21 : q11EdgeS004G030082E2AtanShifted.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1310e26e3246bb89
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G030082E2AtanSeries.lo) = q11EdgeS004G030082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G030082E2AtanSeries.hi) = q11EdgeS004G030082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G030082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aed92f03d72c6122 : q11EdgeS004G030082E2AtanPositive.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65f3878300d1f6bc : q11EdgeS004G030082E2AtanPositive.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G030082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G030082E2AtanPositive_exact : atanP q11EdgeS004G030082E2AtanMagnitude = q11EdgeS004G030082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G030082E2AtanMagnitude q11EdgeS004G030082E2AtanReduced q11EdgeS004G030082E2AtanShifted q11EdgeS004G030082E2AtanPositive
    q11EdgeS004G030082E2AtanReduced_exact q11EdgeS004G030082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2AtanMagnitude = N3.frac (776105215142568406351) (5851776678550000000000) := rfl
  have hInt5 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (776105215142568406351 : Int) * 1 ≤ (1 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5075671463407431593649 rfl
  have hBridge8 : q11EdgeS004G030082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082E2AtanShifted.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e599318e671aab
  have hBridge10 : q11EdgeS004G030082E2AtanShifted.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1310e26e3246bb89
  have hBridge11 : q11EdgeS004G030082E2AtanPositive.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aed92f03d72c6122
  have hBridge12 : q11EdgeS004G030082E2AtanPositive.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f3878300d1f6bc
  have hInt13 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G030082E2AtanShifted.lo = q11EdgeS004G030082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G030082E2AtanShifted.hi = q11EdgeS004G030082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G030082E2AtanValue_exact : atanI q11EdgeS004G030082E2AtanArgument = q11EdgeS004G030082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G030082E2AtanArgument q11EdgeS004G030082E2AtanMagnitude q11EdgeS004G030082E2AtanPositive q11EdgeS004G030082E2AtanValue
    q11EdgeS004G030082E2AtanMagnitude_exact q11EdgeS004G030082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2AtanArgument = N3.frac (-776105215142568406351) (5851776678550000000000) := rfl
  have hInt5 : 0 < (5851776678550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851776678549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-776105215142568406351 : Int) * 1 < (0 : Int) * 5851776678550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776105215142568406350 rfl
  have hBridge8 : q11EdgeS004G030082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G030082E2AtanPositive.lo = N3.frac (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aed92f03d72c6122
  have hBridge10 : q11EdgeS004G030082E2AtanPositive.hi = N3.frac (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65f3878300d1f6bc
  have hBridge11 : (-q11EdgeS004G030082E2AtanPositive.hi) = N3.frac (-4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-144979125179 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (-4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21205664375540331404373609109146420855901757622369402091787701744274175465168436012378182913237363519370933342401461558379547697377471256246176329094388658813905403904 rfl
  have hInt14 : (-4138778117712858671697278765750307129212110423721173626987133186512896346343755959301193841488819614993906837607331915524837795821364075545642653034063500751386174071 : Int) * 1099511627776 < ((-144979125179 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10182541751464996734596044287289555983929850265207300026616477998209054439995926121175207357408840909400139004108306595264526870585372674919413174905611341186094596095 rfl
  have hBridge15 : (rdn (-q11EdgeS004G030082E2AtanPositive.hi)) = N3.frac (-144979125179) 1099511627776 := root129_rdn_cert (-144979125179 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G030082E2AtanPositive.lo) = N3.frac (-4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-144979125177 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (-4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23993486370943469319844796318024202215988227484388993353872725081372636966580667985998935442566330949288310634040944202659193348322036244962077271178629083897226330111 rfl
  have hInt19 : (-4138778117681775755192305669320666810569156345225571039933264145593070923410054537688101348984041065147551263617647744388597201981603780405759225597300296104387026313 : Int) * 1099511627776 ≤ (-144979125177 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7394719756061858819124857078411774623843380403187708764531454661110592938583694147554454828079873479482761712468823950984881219640807686203512232821370916102773669888 rfl
  have hBridge20 : (rup (-q11EdgeS004G030082E2AtanPositive.lo)) = N3.frac (-144979125177) 1099511627776 := root129_rup_cert (-144979125177 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G030082E2AtanValue.lo = N3.frac (-144979125179) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G030082E2AtanValue.hi = N3.frac (-144979125177) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-144979125179 : Int) * 1099511627776 = (-144979125179 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G030082E2AtanPositive.hi)) = q11EdgeS004G030082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-144979125177 : Int) * 1099511627776 = (-144979125177 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G030082E2AtanPositive.lo)) = q11EdgeS004G030082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G030082E2 : EV := ⟨⟨((9720959029 : Rat) / 1099511627776), ((1215119879 : Rat) / 137438953472)⟩, ⟨((-145209357211 : Rat) / 2199023255552), ((-145209357209 : Rat) / 2199023255552)⟩, ⟨((-144979125179 : Rat) / 1099511627776), ((-144979125177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G030082E2AtU_exact : edge q11EdgeS004G030082E2U q11EdgeS004G030082Y = q11EdgeS004G030082E2 := by
  refine q11Edge082_exact q11EdgeS004G030082E2U q11EdgeS004G030082Y q11EdgeS004G030082E2LogArgument q11EdgeS004G030082E2AtanArgument q11EdgeS004G030082E2LogValue q11EdgeS004G030082E2AtanValue q11EdgeS004G030082E2
    q11EdgeS004G030082E2LogArgument_exact q11EdgeS004G030082E2AtanArgument_exact q11EdgeS004G030082E2LogValue_exact q11EdgeS004G030082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G030082E2U = N3.frac (-776105215142568406351) (6305973962953478005000) := rfl
  have hBridge5 : q11EdgeS004G030082Y = N3.frac (1170355335710000000) (1261194792590695601) := rfl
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
  have hInt16 : 0 < (6305973962953478005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305973962953478004999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-776105215142568406351 : Int) * 1 < (0 : Int) * 6305973962953478005000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776105215142568406350 rfl
  have hBridge19 : q11EdgeS004G030082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1261194792590695601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261194792590695600 rfl
  have hInt22 : (0 : Int) * 1261194792590695601 ≤ (1170355335710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1170355335710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G030082E2LogValue.lo = N3.frac (-145209357211) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G030082E2LogValue.hi = N3.frac (-145209357209) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-145209357211 : Int) * (2199023255552 : Int) = (-145209357211 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) = N3.frac (-145209357211) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-145209357209 : Int) * (2199023255552 : Int) = (-145209357209 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) = N3.frac (-145209357209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G030082E2AtanValue.lo = N3.frac (-144979125179) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G030082E2AtanValue.hi = N3.frac (-144979125177) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-145209357209 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2344232612761 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2344232612761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-776105215142568406351 : Int) * (-2344232612761 : Int) * (13866983393440104243676326133760000 : Int) = (1819371156271101156332376676045111 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) - (1 : Rat))) = N3.frac (1819371156271101156332376676045111) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1170355335710000000 : Int) * (-144979125179 : Int) * (10833580776125081440372129792 : Int) = (-1325602286873520772203828125 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.lo) = N3.frac (-1325602286873520772203828125) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1819371156271101156332376676045111 : Int) * 10833580776125081440372129792 + (-1325602286873520772203828125 : Int) * 13866983393440104243676326133760000) * (13866983393440104243676326133760000 : Int) = (122600229072994567911476676045111 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge57 : ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.lo)) = N3.frac (122600229072994567911476676045111) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-145209357211 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2344232612763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2344232612763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6305973962953478005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-776105215142568406351 : Int) * (-2344232612763 : Int) * (13866983393440104243676326133760000 : Int) = (1819371156272653366762661812857813 : Int) * 6305973962953478005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) - (1 : Rat))) = N3.frac (1819371156272653366762661812857813) (13866983393440104243676326133760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1261194792590695601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1170355335710000000 : Int) * (-144979125177 : Int) * (10833580776125081440372129792 : Int) = (-1325602286855233970083359375 : Int) * 1261194792590695601 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.hi) = N3.frac (-1325602286855233970083359375) (10833580776125081440372129792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13866983393440104243676326133760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10833580776125081440372129792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (76613167919558586981637160960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1819371156272653366762661812857813 : Int) * 10833580776125081440372129792 + (-1325602286855233970083359375 : Int) * 13866983393440104243676326133760000) * (76613167919558586981637160960000 : Int) = (677349332032894392574374656673 : Int) * 13866983393440104243676326133760000 * 10833580776125081440372129792 := rfl
  have hBridge77 : ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.hi)) = N3.frac (677349332032894392574374656673) (76613167919558586981637160960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13866983393440104243676326133760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (9720959029 : Int) * 13866983393440104243676326133760000 ≤ (122600229072994567911476676045111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10304096168886898066694887897563136 rfl
  have hInt80 : (122600229072994567911476676045111 : Int) * 1099511627776 < ((9720959029 : Int)+1) * 13866983393440104243676326133760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3562887224553206176981438236196863 rfl
  have hBridge81 : (rdn ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.lo))) = N3.frac (9720959029) 1099511627776 := root129_rdn_cert (9720959029 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (76613167919558586981637160960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((9720959032 : Int)-1) * 76613167919558586981637160960000 < (677349332032894392574374656673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55321485103408654904498740789247 rfl
  have hInt84 : (677349332032894392574374656673 : Int) * 1099511627776 ≤ (9720959032 : Int) * 76613167919558586981637160960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21291682816149932077138420170752 rfl
  have hBridge85 : (rup ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.hi))) = N3.frac (9720959032) 1099511627776 := root129_rup_cert (9720959032 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G030082E2.g.lo = N3.frac (9720959029) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9720959029 : Int) * 1099511627776 = (9720959029 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.lo))) = q11EdgeS004G030082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G030082E2.g.hi = N3.frac (1215119879) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9720959032 : Int) * 137438953472 = (1215119879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G030082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G030082Y * q11EdgeS004G030082E2AtanValue.hi))) = q11EdgeS004G030082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G030082E2.l.lo = N3.frac (-145209357211) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-145209357211 : Int) * 2199023255552 = (-145209357211 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.lo) = q11EdgeS004G030082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G030082E2.l.hi = N3.frac (-145209357209) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-145209357209 : Int) * 2199023255552 = (-145209357209 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G030082E2LogValue.hi) = q11EdgeS004G030082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G030082E2.a.lo = N3.frac (-144979125179) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-144979125179 : Int) * 1099511627776 = (-144979125179 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G030082E2AtanValue.lo = q11EdgeS004G030082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G030082E2.a.hi = N3.frac (-144979125177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-144979125177 : Int) * 1099511627776 = (-144979125177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G030082E2AtanValue.hi = q11EdgeS004G030082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G030082E2_exact : edge (q11EdgeS004G030082X - 2) q11EdgeS004G030082Y = q11EdgeS004G030082E2 := by
  rw [q11EdgeS004G030082E2U_exact]
  exact q11EdgeS004G030082E2AtU_exact

end Li2Lean.P0.Q11Data
end
