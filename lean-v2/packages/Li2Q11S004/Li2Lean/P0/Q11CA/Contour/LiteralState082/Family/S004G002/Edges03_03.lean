/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082P03U : Rat := ((86309871520033992159 : Rat) / 53560537254858111250)
def q11EdgeS004G002082P03LogArgument : Rat := ((8382984592714845888458205978826873481281 : Rat) / 2868731151029043659664139369917376562500)
def q11EdgeS004G002082P03AtanArgument : Rat := ((86309871520033992159 : Rat) / 30554716017500000000)
theorem q11EdgeS004G002082P03U_exact : q11EdgeS004G002082X - pinnedEdge 3 = q11EdgeS004G002082P03U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 32 - (20 : Int) * 214242149019432445000) * (53560537254858111250 : Int) = (86309871520033992159 : Int) * 214242149019432445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G002082X - pinnedEdge 3) = N3.frac (86309871520033992159) (53560537254858111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082P03U = N3.frac (86309871520033992159) (53560537254858111250) := rfl
  have hInt9 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86309871520033992159 : Int) * 53560537254858111250 = (86309871520033992159 : Int) * 53560537254858111250 := rfl
  have hBridge12 : (q11EdgeS004G002082X - pinnedEdge 3) = q11EdgeS004G002082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082P03LogArgument_exact : q11EdgeS004G002082P03U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082P03LogArgument := by
  have hBridge1 : q11EdgeS004G002082P03U = N3.frac (86309871520033992159) (53560537254858111250) := rfl
  have hInt2 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86309871520033992159 : Int) * (86309871520033992159 : Int) * (2868731151029043659664139369917376562500 : Int) = (7449393921804774828151955978826873481281 : Int) * 53560537254858111250 * 53560537254858111250 := rfl
  have hBridge6 : (q11EdgeS004G002082P03U * q11EdgeS004G002082P03U) = N3.frac (7449393921804774828151955978826873481281) (2868731151029043659664139369917376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03U ^ 2) = (q11EdgeS004G002082P03U * q11EdgeS004G002082P03U) := pow_two q11EdgeS004G002082P03U
  have hBridge8 : (q11EdgeS004G002082P03U ^ 2) = N3.frac (7449393921804774828151955978826873481281) (2868731151029043659664139369917376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7449393921804774828151955978826873481281 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 2868731151029043659664139369917376562500) * (2868731151029043659664139369917376562500 : Int) = (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082P03U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082P03LogArgument = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := rfl
  have hInt23 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 = (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 := rfl
  have hBridge26 : ((q11EdgeS004G002082P03U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082P03AtanArgument_exact : q11EdgeS004G002082P03U / q11EdgeS004G002082Y = q11EdgeS004G002082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G002082P03U = N3.frac (86309871520033992159) (53560537254858111250) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86309871520033992159 : Int) * 42848429803886489 * (30554716017500000000 : Int) = (86309871520033992159 : Int) * 53560537254858111250 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082P03U / q11EdgeS004G002082Y) = N3.frac (86309871520033992159) (30554716017500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082P03AtanArgument = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hInt10 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86309871520033992159 : Int) * 30554716017500000000 = (86309871520033992159 : Int) * 30554716017500000000 := rfl
  have hBridge13 : (q11EdgeS004G002082P03U / q11EdgeS004G002082Y) = q11EdgeS004G002082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082P03LogK : Int := 2
def q11EdgeS004G002082P03LogDown : Rat := ((401623076105 : Rat) / 549755813888)
def q11EdgeS004G002082P03LogUp : Rat := ((803246152211 : Rat) / 1099511627776)
def q11EdgeS004G002082P03LogY : Rat := ((-148132737783 : Rat) / 951378889993)
theorem q11EdgeS004G002082P03LogK_exact : logRed q11EdgeS004G002082P03LogArgument = q11EdgeS004G002082P03LogK := by
  have hBridge1 : q11EdgeS004G002082P03LogArgument = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := rfl
  have hInt2 : (2868731151029043659664139369917376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1398109218546440408008661242993915252621 : Int) * 8382984592714845888458205978826873481281 + (-4085544242723198304597000657095976316611 : Int) * 2868731151029043659664139369917376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082P03LogArgument.num = (8382984592714845888458205978826873481281 : Int) ∧ q11EdgeS004G002082P03LogArgument.den = (2868731151029043659664139369917376562500 : Nat) := N3.canonical hInt2 (1398109218546440408008661242993915252621) (-4085544242723198304597000657095976316611) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8382984592714845888458205978826873481281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8382984592714845888458205978826873481281 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8382984592714845888458205978826873481281 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2868731151029043659664139369917376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2868731151029043659664139369917376562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2868731151029043659664139369917376562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5737462302058087319328278739834753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8382984592714845888458205978826873481281 : Int) * 1 * (5737462302058087319328278739834753125000 : Int) = (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082P03LogArgument / pow2z (1 : Int)) = N3.frac (8382984592714845888458205978826873481281) (5737462302058087319328278739834753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5737462302058087319328278739834753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5737462302058087319328278739834753124999 rfl
  have hInt41 : (4 : Int) * 5737462302058087319328278739834753125000 < (8382984592714845888458205978826873481281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2199104569912188388061502977141607943842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G002082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8382984592714845888458205978826873481281 : Int) - (Nat.log2 2868731151029043659664139369917376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G002082P03LogDown_exact : rdn (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK) = q11EdgeS004G002082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogArgument = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := rfl
  have hInt10 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8382984592714845888458205978826873481281 : Int) * 1 * (11474924604116174638656557479669506250000 : Int) = (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK) = N3.frac (8382984592714845888458205978826873481281) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11474924604116174638656557479669506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (803246152210 : Int) * 11474924604116174638656557479669506250000 ≤ (8382984592714845888458205978826873481281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 853787494396067495404854513033863161056 rfl
  have hInt18 : (8382984592714845888458205978826873481281 : Int) * 1099511627776 < ((803246152210 : Int)+1) * 11474924604116174638656557479669506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10621137109720107143251702966635643088943 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK)) = N3.frac (803246152210) 1099511627776 := root129_rdn_cert (803246152210 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P03LogDown = N3.frac (401623076105) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803246152210 : Int) * 549755813888 = (401623076105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK)) = q11EdgeS004G002082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P03LogUp_exact : rup (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK) = q11EdgeS004G002082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G002082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G002082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogArgument = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := rfl
  have hInt10 : (2868731151029043659664139369917376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11474924604116174638656557479669506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8382984592714845888458205978826873481281 : Int) * 1 * (11474924604116174638656557479669506250000 : Int) = (8382984592714845888458205978826873481281 : Int) * 2868731151029043659664139369917376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK) = N3.frac (8382984592714845888458205978826873481281) (11474924604116174638656557479669506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11474924604116174638656557479669506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((803246152211 : Int)-1) * 11474924604116174638656557479669506250000 < (8382984592714845888458205978826873481281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853787494396067495404854513033863161055 rfl
  have hInt18 : (8382984592714845888458205978826873481281 : Int) * 1099511627776 ≤ (803246152211 : Int) * 11474924604116174638656557479669506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10621137109720107143251702966635643088944 rfl
  have hBridge19 : (rup (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK)) = N3.frac (803246152211) 1099511627776 := root129_rup_cert (803246152211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082P03LogUp = N3.frac (803246152211) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (803246152211 : Int) * 1099511627776 = (803246152211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082P03LogArgument / pow2z q11EdgeS004G002082P03LogK)) = q11EdgeS004G002082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082P03LogY_exact : logCoordinate q11EdgeS004G002082P03LogDown = q11EdgeS004G002082P03LogY := by
  have hBridge1 : q11EdgeS004G002082P03LogDown = N3.frac (401623076105) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((401623076105 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-148132737783 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082P03LogDown - (1 : Rat)) = N3.frac (-148132737783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((401623076105 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (951378889993 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082P03LogDown + (1 : Rat)) = N3.frac (951378889993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-148132737783 : Int) * 549755813888 * (951378889993 : Int) = (-148132737783 : Int) * 549755813888 * (951378889993 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082P03LogDown - (1 : Rat)) / (q11EdgeS004G002082P03LogDown + (1 : Rat))) = N3.frac (-148132737783) (951378889993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082P03LogDown = ((q11EdgeS004G002082P03LogDown - (1 : Rat)) / (q11EdgeS004G002082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082P03LogDown = N3.frac (-148132737783) (951378889993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt23 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-148132737783 : Int) * 951378889993 = (-148132737783 : Int) * 951378889993 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082P03LogDown = q11EdgeS004G002082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082P03LogH0 : Rat := ((33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164 : Rat) / 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695)
def q11EdgeS004G002082P03LogH1 : Rat := ((37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263 : Rat) / 110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165)
def q11EdgeS004G002082P03LogH2 : Rat := ((8300649805478557893949513715903242065792864480774824700027371483307595424 : Rat) / 40783430498231724201324688040509311698878932571499383427139762231110570695)
def q11EdgeS004G002082P03LogH3 : Rat := ((1312142233176145581483800540848148785214014300913 : Rat) / 9011700048344140635847219373112793892001192146411)
def q11EdgeS004G002082P03LogH4 : Rat := ((10153829487595224072736340 : Rat) / 89607057440106966758464851)
def q11EdgeS004G002082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P03LogP1 : Rat := ((21943308003087035755089 : Rat) / 905121792324312795540049)
def q11EdgeS004G002082P03LogP2 : Rat := ((481508766118343552771390778577197912389397921 : Rat) / 819245458940376421440656306646617626545562922401)
def q11EdgeS004G002082P03LogP3 : Rat := ((10565895161121211805672994831642800819259326277613467479252321769969 : Rat) / 741516918149667712751357964372896576343253319481806971402541131474737649)
def q11EdgeS004G002082P03LogP4 : Rat := ((231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241 : Rat) / 671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801)
def q11EdgeS004G002082P03LogP5 : Rat := ((5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449 : Rat) / 607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249)
def q11EdgeS004G002082P03LogP6 : Rat := ((111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961 : Rat) / 549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201)
theorem q11EdgeS004G002082P03LogH6_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 6 0 = q11EdgeS004G002082P03LogH6 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082P03LogH5_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 5 1 = q11EdgeS004G002082P03LogH5 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 905121792324312795540049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH6)) = q11EdgeS004G002082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 5 0 q11EdgeS004G002082P03LogH6 q11EdgeS004G002082P03LogH5 q11EdgeS004G002082P03LogH6_exact hBridge32
theorem q11EdgeS004G002082P03LogH4_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 4 2 = q11EdgeS004G002082P03LogH4 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH4 = N3.frac (10153829487595224072736340) (89607057440106966758464851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9956339715567440750940539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (1 : Int) * (9956339715567440750940539 : Int) = (21943308003087035755089 : Int) * 905121792324312795540049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH5) = N3.frac (21943308003087035755089) (9956339715567440750940539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9956339715567440750940539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89607057440106966758464851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9956339715567440750940539 + (21943308003087035755089 : Int) * 9) * (89607057440106966758464851 : Int) = (10153829487595224072736340 : Int) * 9 * 9956339715567440750940539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH5)) = N3.frac (10153829487595224072736340) (89607057440106966758464851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89607057440106966758464851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89607057440106966758464851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10153829487595224072736340 : Int) * 89607057440106966758464851 = (10153829487595224072736340 : Int) * 89607057440106966758464851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH5)) = q11EdgeS004G002082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 4 1 q11EdgeS004G002082P03LogH5 q11EdgeS004G002082P03LogH4 q11EdgeS004G002082P03LogH5_exact hBridge32
theorem q11EdgeS004G002082P03LogH3_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 3 3 = q11EdgeS004G002082P03LogH3 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH3 = N3.frac (1312142233176145581483800540848148785214014300913) (9011700048344140635847219373112793892001192146411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH4 = N3.frac (10153829487595224072736340) (89607057440106966758464851) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89607057440106966758464851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (10153829487595224072736340 : Int) * (9011700048344140635847219373112793892001192146411 : Int) = (24756511984125490648483487546321086356701137140 : Int) * 905121792324312795540049 * 89607057440106966758464851 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH4) = N3.frac (24756511984125490648483487546321086356701137140) (9011700048344140635847219373112793892001192146411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9011700048344140635847219373112793892001192146411 + (24756511984125490648483487546321086356701137140 : Int) * 7) * (9011700048344140635847219373112793892001192146411 : Int) = (1312142233176145581483800540848148785214014300913 : Int) * 7 * 9011700048344140635847219373112793892001192146411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH4)) = N3.frac (1312142233176145581483800540848148785214014300913) (9011700048344140635847219373112793892001192146411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1312142233176145581483800540848148785214014300913 : Int) * 9011700048344140635847219373112793892001192146411 = (1312142233176145581483800540848148785214014300913 : Int) * 9011700048344140635847219373112793892001192146411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH4)) = q11EdgeS004G002082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 3 2 q11EdgeS004G002082P03LogH4 q11EdgeS004G002082P03LogH3 q11EdgeS004G002082P03LogH4_exact hBridge32
theorem q11EdgeS004G002082P03LogH2_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 2 4 = q11EdgeS004G002082P03LogH2 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH2 = N3.frac (8300649805478557893949513715903242065792864480774824700027371483307595424) (40783430498231724201324688040509311698878932571499383427139762231110570695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH3 = N3.frac (1312142233176145581483800540848148785214014300913) (9011700048344140635847219373112793892001192146411) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9011700048344140635847219373112793892001192146411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8156686099646344840264937608101862339775786514299876685427952446222114139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (1312142233176145581483800540848148785214014300913 : Int) * (8156686099646344840264937608101862339775786514299876685427952446222114139 : Int) = (28792741166442610736915221560275945203415593294989602919883807417096257 : Int) * 905121792324312795540049 * 9011700048344140635847219373112793892001192146411 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH3) = N3.frac (28792741166442610736915221560275945203415593294989602919883807417096257) (8156686099646344840264937608101862339775786514299876685427952446222114139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8156686099646344840264937608101862339775786514299876685427952446222114139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40783430498231724201324688040509311698878932571499383427139762231110570695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8156686099646344840264937608101862339775786514299876685427952446222114139 + (28792741166442610736915221560275945203415593294989602919883807417096257 : Int) * 5) * (40783430498231724201324688040509311698878932571499383427139762231110570695 : Int) = (8300649805478557893949513715903242065792864480774824700027371483307595424 : Int) * 5 * 8156686099646344840264937608101862339775786514299876685427952446222114139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH3)) = N3.frac (8300649805478557893949513715903242065792864480774824700027371483307595424) (40783430498231724201324688040509311698878932571499383427139762231110570695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40783430498231724201324688040509311698878932571499383427139762231110570695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40783430498231724201324688040509311698878932571499383427139762231110570695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8300649805478557893949513715903242065792864480774824700027371483307595424 : Int) * 40783430498231724201324688040509311698878932571499383427139762231110570695 = (8300649805478557893949513715903242065792864480774824700027371483307595424 : Int) * 40783430498231724201324688040509311698878932571499383427139762231110570695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH3)) = q11EdgeS004G002082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 2 3 q11EdgeS004G002082P03LogH3 q11EdgeS004G002082P03LogH2 q11EdgeS004G002082P03LogH3_exact hBridge32
theorem q11EdgeS004G002082P03LogH1_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 1 5 = q11EdgeS004G002082P03LogH1 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH1 = N3.frac (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263) (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH2 = N3.frac (8300649805478557893949513715903242065792864480774824700027371483307595424) (40783430498231724201324688040509311698878932571499383427139762231110570695) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40783430498231724201324688040509311698878932571499383427139762231110570695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (8300649805478557893949513715903242065792864480774824700027371483307595424 : Int) * (36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055 : Int) = (182143715307380486002750376855436577506666816602140080658585179780266029774162960798976761112736 : Int) * 905121792324312795540049 * 40783430498231724201324688040509311698878932571499383427139762231110570695 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH2) = N3.frac (182143715307380486002750376855436577506666816602140080658585179780266029774162960798976761112736) (36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055 + (182143715307380486002750376855436577506666816602140080658585179780266029774162960798976761112736 : Int) * 3) * (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 : Int) = (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263 : Int) * 3 * 36913971709693539396947594303607053501697708392341328317015214061414763562851392029289575118264055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH2)) = N3.frac (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263) (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263 : Int) * 110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 = (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263 : Int) * 110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH2)) = q11EdgeS004G002082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 1 4 q11EdgeS004G002082P03LogH2 q11EdgeS004G002082P03LogH1 q11EdgeS004G002082P03LogH2_exact hBridge32
theorem q11EdgeS004G002082P03LogH0_exact : hsum (q11EdgeS004G002082P03LogY ^ 2) 0 6 = q11EdgeS004G002082P03LogH0 := by
  have hBridge1 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt2 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge6 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge8 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082P03LogH0 = N3.frac (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164) (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082P03LogH1 = N3.frac (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263) (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165) := rfl
  have hInt19 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21943308003087035755089 : Int) * (37460402855615680854955845434173363234217708842147748558990969600755561652173880911686505401602263 : Int) * (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) = (274001719260165339215107709318175764747317688531281788038076714016440773849347009510097558769851288477630306383552055469 : Int) * 905121792324312795540049 * 110741915129080618190842782910821160505093125177023984951045642184244290688554176087868725354792165 := rfl
  have hBridge23 : ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH1) = N3.frac (274001719260165339215107709318175764747317688531281788038076714016440773849347009510097558769851288477630306383552055469) (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 + (274001719260165339215107709318175764747317688531281788038076714016440773849347009510097558769851288477630306383552055469 : Int) * 1) * (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) = (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164 : Int) * 1 * 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH1)) = N3.frac (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164) (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164 : Int) * 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 = (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164 : Int) * 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082P03LogY ^ 2) * q11EdgeS004G002082P03LogH1)) = q11EdgeS004G002082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 0 5 q11EdgeS004G002082P03LogH1 q11EdgeS004G002082P03LogH0 q11EdgeS004G002082P03LogH1_exact hBridge32
theorem q11EdgeS004G002082P03LogP0_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P03LogP0 := by
  have hBridge1 : q11EdgeS004G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082P03LogP1_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P03LogP1 := by
  have hBridge1 : q11EdgeS004G002082P03LogP1 = N3.frac (21943308003087035755089) (905121792324312795540049) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21943308003087035755089 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 1 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP0 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21943308003087035755089 : Int) * 905121792324312795540049 = (21943308003087035755089 : Int) * 905121792324312795540049 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP0 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 0 q11EdgeS004G002082P03LogP0 q11EdgeS004G002082P03LogP1 q11EdgeS004G002082P03LogP0_exact hBridge19
theorem q11EdgeS004G002082P03LogP2_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P03LogP2 := by
  have hBridge1 : q11EdgeS004G002082P03LogP2 = N3.frac (481508766118343552771390778577197912389397921) (819245458940376421440656306646617626545562922401) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP1 = N3.frac (21943308003087035755089) (905121792324312795540049) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (819245458940376421440656306646617626545562922401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21943308003087035755089 : Int) * (21943308003087035755089 : Int) * (819245458940376421440656306646617626545562922401 : Int) = (481508766118343552771390778577197912389397921 : Int) * 905121792324312795540049 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP1 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (481508766118343552771390778577197912389397921) (819245458940376421440656306646617626545562922401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819245458940376421440656306646617626545562922401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (819245458940376421440656306646617626545562922401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481508766118343552771390778577197912389397921 : Int) * 819245458940376421440656306646617626545562922401 = (481508766118343552771390778577197912389397921 : Int) * 819245458940376421440656306646617626545562922401 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP1 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 1 q11EdgeS004G002082P03LogP1 q11EdgeS004G002082P03LogP2 q11EdgeS004G002082P03LogP1_exact hBridge19
theorem q11EdgeS004G002082P03LogP3_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P03LogP3 := by
  have hBridge1 : q11EdgeS004G002082P03LogP3 = N3.frac (10565895161121211805672994831642800819259326277613467479252321769969) (741516918149667712751357964372896576343253319481806971402541131474737649) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP2 = N3.frac (481508766118343552771390778577197912389397921) (819245458940376421440656306646617626545562922401) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (819245458940376421440656306646617626545562922401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741516918149667712751357964372896576343253319481806971402541131474737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481508766118343552771390778577197912389397921 : Int) * (21943308003087035755089 : Int) * (741516918149667712751357964372896576343253319481806971402541131474737649 : Int) = (10565895161121211805672994831642800819259326277613467479252321769969 : Int) * 819245458940376421440656306646617626545562922401 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP2 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (10565895161121211805672994831642800819259326277613467479252321769969) (741516918149667712751357964372896576343253319481806971402541131474737649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741516918149667712751357964372896576343253319481806971402541131474737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741516918149667712751357964372896576343253319481806971402541131474737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10565895161121211805672994831642800819259326277613467479252321769969 : Int) * 741516918149667712751357964372896576343253319481806971402541131474737649 = (10565895161121211805672994831642800819259326277613467479252321769969 : Int) * 741516918149667712751357964372896576343253319481806971402541131474737649 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP2 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 2 q11EdgeS004G002082P03LogP2 q11EdgeS004G002082P03LogP3 q11EdgeS004G002082P03LogP2_exact hBridge19
theorem q11EdgeS004G002082P03LogP4_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P03LogP4 := by
  have hBridge1 : q11EdgeS004G002082P03LogP4 = N3.frac (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241) (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP3 = N3.frac (10565895161121211805672994831642800819259326277613467479252321769969) (741516918149667712751357964372896576343253319481806971402541131474737649) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (741516918149667712751357964372896576343253319481806971402541131474737649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10565895161121211805672994831642800819259326277613467479252321769969 : Int) * (21943308003087035755089 : Int) * (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 : Int) = (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241 : Int) * 741516918149667712751357964372896576343253319481806971402541131474737649 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP3 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241) (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241 : Int) * 671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 = (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241 : Int) * 671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP3 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 3 q11EdgeS004G002082P03LogP3 q11EdgeS004G002082P03LogP4 q11EdgeS004G002082P03LogP3_exact hBridge19
theorem q11EdgeS004G002082P03LogP5_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P03LogP5 := by
  have hBridge1 : q11EdgeS004G002082P03LogP5 = N3.frac (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449) (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP4 = N3.frac (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241) (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231850691848809672132021704275526559093576156439578863954335216530224154028312644879122241 : Int) * (21943308003087035755089 : Int) * (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 : Int) = (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449 : Int) * 671163121994427989035410805520128245485412879860751423945731164752995701142752582350719547604801 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP4 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449) (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449 : Int) * 607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 = (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449 : Int) * 607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP4 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 4 q11EdgeS004G002082P03LogP4 q11EdgeS004G002082P03LogP5 q11EdgeS004G002082P03LogP4_exact hBridge19
theorem q11EdgeS004G002082P03LogP6_exact : (q11EdgeS004G002082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P03LogP6 := by
  have hBridge1 : q11EdgeS004G002082P03LogP6 = N3.frac (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961) (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201) := rfl
  have hBridge2 : q11EdgeS004G002082P03LogP5 = N3.frac (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449) (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249) := rfl
  have hBridge3 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hInt4 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge8 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge10 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge9.trans hBridge8
  have hInt11 : (607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5087571141967251444551366143238718290724879213264374251543857319661835940459109922798420470682215836376968834449 : Int) * (21943308003087035755089 : Int) * (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 : Int) = (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961 : Int) * 607484367921578063808087268168814242985591605841604160951103148047467654496742355404192208799558705014164308693220175249 * 905121792324312795540049 := rfl
  have hBridge15 : (q11EdgeS004G002082P03LogP5 * (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961) (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961 : Int) * 549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 = (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961 : Int) * 549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 := rfl
  have hBridge19 : (q11EdgeS004G002082P03LogP5 * (q11EdgeS004G002082P03LogY ^ 2)) = q11EdgeS004G002082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03LogY ^ 2) 5 q11EdgeS004G002082P03LogP5 q11EdgeS004G002082P03LogP6 q11EdgeS004G002082P03LogP5_exact hBridge19
def q11EdgeS004G002082P03LogPositive : QI := ⟨((1179043903417 : Rat) / 1099511627776), ((589521951781 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P03LogPositive_exact : logPos q11EdgeS004G002082P03LogArgument q11EdgeS004G002082P03LogK = q11EdgeS004G002082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082P03LogArgument q11EdgeS004G002082P03LogK q11EdgeS004G002082P03LogDown q11EdgeS004G002082P03LogUp q11EdgeS004G002082P03LogY q11EdgeS004G002082P03LogH0 q11EdgeS004G002082P03LogP6 q11EdgeS004G002082P03LogPositive
    q11EdgeS004G002082P03LogDown_exact q11EdgeS004G002082P03LogUp_exact q11EdgeS004G002082P03LogY_exact q11EdgeS004G002082P03LogH0_exact q11EdgeS004G002082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03LogDown = N3.frac (401623076105) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082P03LogUp = N3.frac (803246152211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082P03LogY = N3.frac (-148132737783) (951378889993) := rfl
  have hBridge7 : q11EdgeS004G002082P03LogH0 = N3.frac (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164) (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695) := rfl
  have hBridge8 : q11EdgeS004G002082P03LogP6 = N3.frac (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961) (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (401623076105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401623076104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (951378889993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951378889992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-148132737783 : Int) * 1 < (0 : Int) * 951378889993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148132737782 rfl
  have hBridge16 : q11EdgeS004G002082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082P03LogY) = N3.frac (148132737783) (951378889993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-148132737783) (951378889993))
  have hInt18 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-148132737783 : Int) * (33685641954946958848659907458602959128954856009819510640348749856627161771170176556740669042745580064256667284510661694164 : Int) * (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) = (-4989946366764181354801829652510278072157335768147115242844159782183610199444273612949479348441016630040765185665892506209418353398412 : Int) * 951378889993 * 33411640235686793509444799749284783364207538321288228852310673142610720997320829547230571483975728775779036978127109638695 := rfl
  have hBridge22 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0) = N3.frac (-4989946366764181354801829652510278072157335768147115242844159782183610199444273612949479348441016630040765185665892506209418353398412) (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4989946366764181354801829652510278072157335768147115242844159782183610199444273612949479348441016630040765185665892506209418353398412 : Int) * (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) = (-9979892733528362709603659305020556144314671536294230485688319564367220398888547225898958696882033260081530371331785012418836706796824 : Int) * 1 * 31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) = N3.frac (-9979892733528362709603659305020556144314671536294230485688319564367220398888547225898958696882033260081530371331785012418836706796824) (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523113151901740742868232518323843612899025210489957419774837459310284076404251997112506475361085814153335807719870134776309251490933664785395091341340559593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148132737783 : Int) * (111638140555804638383047429181899865575449014290046282556174244505591902691765865800413189147539706653746420192129066951902288950260961 : Int) * (523113151901740742868232518323843612899025210489957419774837459310284076404251997112506475361085814153335807719870134776309251490933664785395091341340559593 : Int) = (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 951378889993 * 549847339902181006189392940353311143451478504525276747843873639602399830294183630587563027360422886138306861026565643897664379538857873378047201 := rfl
  have hBridge32 : ((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) = N3.frac (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463) (523113151901740742868232518323843612899025210489957419774837459310284076404251997112506475361085814153335807719870134776309251490933664785395091341340559593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (951378889993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-148132737783 : Int) * (-148132737783 : Int) * (905121792324312795540049 : Int) = (21943308003087035755089 : Int) * 951378889993 * 951378889993 := rfl
  have hBridge37 : (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) = N3.frac (21943308003087035755089) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082P03LogY ^ 2) = (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogY) := pow_two q11EdgeS004G002082P03LogY
  have hBridge39 : (q11EdgeS004G002082P03LogY ^ 2) = N3.frac (21943308003087035755089) (905121792324312795540049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 905121792324312795540049 - (21943308003087035755089 : Int) * 1) * (905121792324312795540049 : Int) = (883178484321225759784960 : Int) * 1 * 905121792324312795540049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2)) = N3.frac (883178484321225759784960) (905121792324312795540049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (523113151901740742868232518323843612899025210489957419774837459310284076404251997112506475361085814153335807719870134776309251490933664785395091341340559593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (905121792324312795540049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (510431065236731368216943557489746080648133277823572654884067401599755357259580414098506124585028664174830230482673932179316294418670837063625306475824414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (883178484321225759784960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 905121792324312795540049 * (510431065236731368216943557489746080648133277823572654884067401599755357259580414098506124585028664174830230482673932179316294418670837063625306475824414720 : Int) = (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 523113151901740742868232518323843612899025210489957419774837459310284076404251997112506475361085814153335807719870134776309251490933664785395091341340559593 * (883178484321225759784960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))) = N3.frac (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463) (510431065236731368216943557489746080648133277823572654884067401599755357259580414098506124585028664174830230482673932179316294418670837063625306475824414720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (510431065236731368216943557489746080648133277823572654884067401599755357259580414098506124585028664174830230482673932179316294418670837063625306475824414720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * (255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 : Int) = (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 1 * 510431065236731368216943557489746080648133277823572654884067401599755357259580414098506124585028664174830230482673932179316294418670837063625306475824414720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2)))) = N3.frac (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463) (255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G002082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G002082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((803246152211 : Int) * 549755813888 - (401623076105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (803246152210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (401623076105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (803246152210 : Int) = (1 : Int) * 1099511627776 * (401623076105 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) / q11EdgeS004G002082P03LogDown) = N3.frac (1) (803246152210) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9979892733528362709603659305020556144314671536294230485688319564367220398888547225898958696882033260081530371331785012418836706796824 : Int) * 255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 - (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135) * (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) = (-881402653990509294893875942676952521967585574218642220441430562047211587891912259438201207835186433634881326907543524358670700855267993935269188873245580797 : Int) * 31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 * 255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) = N3.frac (-881402653990509294893875942676952521967585574218642220441430562047211587891912259438201207835186433634881326907543524358670700855267993935269188873245580797) (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-881402653990509294893875942676952521967585574218642220441430562047211587891912259438201207835186433634881326907543524358670700855267993935269188873245580797 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960) * (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Int) = (287097905839828412698243685243367673741303318377560157880281678020419838371372767464441169079004168949808404318572155035849205333799212300875990153004538181155195106133139 : Int) * 2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogK : Rat) * L2.lo)) = N3.frac (287097905839828412698243685243367673741303318377560157880281678020419838371372767464441169079004168949808404318572155035849205333799212300875990153004538181155195106133139) (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9979892733528362709603659305020556144314671536294230485688319564367220398888547225898958696882033260081530371331785012418836706796824 : Int) * 255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 + (16537263401534706376171101939454634997050937236313245880827686329004973798647404871842574361047280665320158836895591555278592842106505265234589463 : Int) * 31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135) * (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) = (-881402653626689500060112402401188279299583604283521601242539152669002488653802835867958300654649797691841152270500029946967686639138951408926073038084612611 : Int) * 31787129200273158515024990547180721892685240054190205767328284547603624732532508741542177865659867629253888984089070588123060381079135 * 255215532618365684108471778744873040324066638911786327442033700799877678629790207049253062292514332087415115241336966089658147209335418531812653237912207360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) = N3.frac (-881402653626689500060112402401188279299583604283521601242539152669002488653802835867958300654649797691841152270500029946967686639138951408926073038084612611) (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (803246152210 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-881402653626689500060112402401188279299583604283521601242539152669002488653802835867958300654649797691841152270500029946967686639138951408926073038084612611 : Int) * 803246152210 + (1 : Int) * 2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960) * (561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192 : Int) = (-176280530724638893648636113247783735813719727087586858090915990781945467625530539789797566704744959753215594483912053318328053948489427246341153515710521447 : Int) * 2807370858802022525193189566193603443564733028029649601862370708798654464927692277541783685217657652961566267654706626986239619302689603849939185617034280960 * 803246152210 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) / q11EdgeS004G002082P03LogDown)) = N3.frac (-176280530724638893648636113247783735813719727087586858090915990781945467625530539789797566704744959753215594483912053318328053948489427246341153515710521447) (561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-176280530724638893648636113247783735813719727087586858090915990781945467625530539789797566704744959753215594483912053318328053948489427246341153515710521447 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192) * (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Int) = (287097905874858284319977361977875986724756431734445604130623100501340968453310967643237048752133920100310315659134839388051960656077260907513553909308168320477464390499181 : Int) * 561474171760404505038637913238720688712946605605929920372474141759730892985538455508356737043531530592313253530941325397247923860537920769987837123406856192 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) / q11EdgeS004G002082P03LogDown)) + ((q11EdgeS004G002082P03LogK : Rat) * L2.hi)) = N3.frac (287097905874858284319977361977875986724756431734445604130623100501340968453310967643237048752133920100310315659134839388051960656077260907513553909308168320477464390499181) (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1179043903417 : Int) * 267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 ≤ (287097905839828412698243685243367673741303318377560157880281678020419838371372767464441169079004168949808404318572155035849205333799212300875990153004538181155195106133139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212319939623523272667822506031661759714134436552487281353598019486679095034553456367172463648611820240517535381238463442755424273110206472739050847458939223316742866468864 rfl
  have hInt115 : (287097905839828412698243685243367673741303318377560157880281678020419838371372767464441169079004168949808404318572155035849205333799212300875990153004538181155195106133139 : Int) * 1099511627776 < ((1179043903417 : Int)+1) * 267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55411808843161309584030441794113715174164840565208489087683366774178912866418173494829306868514039302478515229752692847893953483265068552622886257437060776683257133531135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogK : Rat) * L2.lo))) = N3.frac (1179043903417) 1099511627776 := root129_rdn_cert (1179043903417 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1179043903562 : Int)-1) * 267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 < (287097905874858284319977361977875986724756431734445604130623100501340968453310967643237048752133920100310315659134839388051960656077260907513553909308168320477464390499181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174699328017647273917613418560200996203203155881349365565990438188436692918230655283641005124653343510397615253047553179429727311987046581005463126516905522830210504851455 rfl
  have hInt119 : (287097905874858284319977361977875986724756431734445604130623100501340968453310967643237048752133920100310315659134839388051960656077260907513553909308168320477464390499181 : Int) * 1099511627776 ≤ (1179043903562 : Int) * 267731748466684582251852947825775474888299277117695770441281386260858007900971629862001770517125859542996050610991156290649377756375275025361937104896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93032420449037308334239529265574478685096121236346404875290948072421314982740974578360765392472516032598435357943603111219650444388228444356473978379094477169789495148544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) / q11EdgeS004G002082P03LogDown)) + ((q11EdgeS004G002082P03LogK : Rat) * L2.hi))) = N3.frac (1179043903562) 1099511627776 := root129_rup_cert (1179043903562 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082P03LogPositive.lo = N3.frac (1179043903417) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G002082P03LogPositive.hi = N3.frac (589521951781) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1179043903417 : Int) * 1099511627776 = (1179043903417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogK : Rat) * L2.lo))) = q11EdgeS004G002082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1179043903562 : Int) * 549755813888 = (589521951781 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082P03LogY * q11EdgeS004G002082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082P03LogY) * q11EdgeS004G002082P03LogP6) / ((1 : Rat) - (q11EdgeS004G002082P03LogY ^ 2))))) + ((q11EdgeS004G002082P03LogUp - q11EdgeS004G002082P03LogDown) / q11EdgeS004G002082P03LogDown)) + ((q11EdgeS004G002082P03LogK : Rat) * L2.hi))) = q11EdgeS004G002082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082P03LogValue : QI := ⟨((1179043903417 : Rat) / 1099511627776), ((589521951781 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082P03LogValue_exact : logI q11EdgeS004G002082P03LogArgument = q11EdgeS004G002082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082P03LogArgument q11EdgeS004G002082P03LogK q11EdgeS004G002082P03LogPositive q11EdgeS004G002082P03LogValue q11EdgeS004G002082P03LogK_exact q11EdgeS004G002082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03LogArgument = N3.frac (8382984592714845888458205978826873481281) (2868731151029043659664139369917376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2868731151029043659664139369917376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2868731151029043659664139369917376562499 rfl
  have hInt7 : (0 : Int) * 2868731151029043659664139369917376562500 < (8382984592714845888458205978826873481281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8382984592714845888458205978826873481280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P03LogPositive.lo = N3.frac (1179043903417) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G002082P03LogPositive.hi = N3.frac (589521951781) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082P03LogValue.lo = N3.frac (1179043903417) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G002082P03LogValue.hi = N3.frac (589521951781) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1179043903417 : Int) * 1099511627776 = (1179043903417 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G002082P03LogPositive.lo = q11EdgeS004G002082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (589521951781 : Int) * 549755813888 = (589521951781 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082P03LogPositive.hi = q11EdgeS004G002082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082P03AtanMagnitude : Rat := ((86309871520033992159 : Rat) / 30554716017500000000)
def q11EdgeS004G002082P03AtanReduced : Rat := ((30554716017500000000 : Rat) / 86309871520033992159)
def q11EdgeS004G002082P03AtanRatio : Rat := ((35908992549966007841 : Rat) / 375794202097635968636)
def q11EdgeS004G002082P03AtanDown : Rat := ((105063767961 : Rat) / 1099511627776)
def q11EdgeS004G002082P03AtanUp : Rat := ((52531883981 : Rat) / 549755813888)
def q11EdgeS004G002082P03AtanIndex : Nat := 1
theorem q11EdgeS004G002082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082P03AtanArgument = q11EdgeS004G002082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082P03AtanArgument = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30554716017500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30554716017499999999 rfl
  have hInt5 : (0 : Int) * 30554716017500000000 ≤ (86309871520033992159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86309871520033992159 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082P03AtanMagnitude = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hInt8 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86309871520033992159 : Int) * 30554716017500000000 = (86309871520033992159 : Int) * 30554716017500000000 := rfl
  have hBridge11 : q11EdgeS004G002082P03AtanArgument = q11EdgeS004G002082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082P03AtanMagnitude = q11EdgeS004G002082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G002082P03AtanMagnitude = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30554716017500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30554716017499999999 rfl
  have hInt5 : (1 : Int) * 30554716017500000000 < (86309871520033992159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55755155502533992158 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30554716017500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30554716017500000000 * (86309871520033992159 : Int) = (30554716017500000000 : Int) * 1 * (86309871520033992159 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082P03AtanMagnitude) = N3.frac (30554716017500000000) (86309871520033992159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082P03AtanReduced = N3.frac (30554716017500000000) (86309871520033992159) := rfl
  have hInt14 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30554716017500000000 : Int) * 86309871520033992159 = (30554716017500000000 : Int) * 86309871520033992159 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082P03AtanMagnitude) = q11EdgeS004G002082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082P03AtanIndex_exact : atIdx q11EdgeS004G002082P03AtanReduced = q11EdgeS004G002082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G002082P03AtanReduced = N3.frac (30554716017500000000) (86309871520033992159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (86309871520033992159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86309871520033992158 rfl
  have hInt12 : (1 : Int) * 86309871520033992159 ≤ (30554716017500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158127856619966007841 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (86309871520033992159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86309871520033992158 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (30554716017500000000 : Int) * 8 < (3 : Int) * 86309871520033992159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14491886420101976476 rfl
  have hBridge25 : q11EdgeS004G002082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082P03AtanIndex]
theorem q11EdgeS004G002082P03AtanRatio_exact : (q11EdgeS004G002082P03AtanReduced - (q11EdgeS004G002082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082P03AtanReduced * ((q11EdgeS004G002082P03AtanIndex : Rat) / 4)) = q11EdgeS004G002082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G002082P03AtanReduced = N3.frac (30554716017500000000) (86309871520033992159) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345239486080135968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30554716017500000000 : Int) * 4 - (1 : Int) * 86309871520033992159) * (345239486080135968636 : Int) = (35908992549966007841 : Int) * 86309871520033992159 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082P03AtanReduced - ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (35908992549966007841) (345239486080135968636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30554716017500000000 : Int) * (1 : Int) * (86309871520033992159 : Int) = (7638679004375000000 : Int) * 86309871520033992159 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082P03AtanReduced * ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7638679004375000000) (86309871520033992159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 86309871520033992159 + (7638679004375000000 : Int) * 1) * (86309871520033992159 : Int) = (93948550524408992159 : Int) * 1 * 86309871520033992159 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082P03AtanReduced * ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93948550524408992159) (86309871520033992159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (345239486080135968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86309871520033992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375794202097635968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93948550524408992159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (35908992549966007841 : Int) * 86309871520033992159 * (375794202097635968636 : Int) = (35908992549966007841 : Int) * 345239486080135968636 * (93948550524408992159 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P03AtanReduced - ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P03AtanReduced * ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (35908992549966007841) (375794202097635968636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082P03AtanRatio = N3.frac (35908992549966007841) (375794202097635968636) := rfl
  have hInt35 : (375794202097635968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (375794202097635968636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (35908992549966007841 : Int) * 375794202097635968636 = (35908992549966007841 : Int) * 375794202097635968636 := rfl
  have hBridge38 : ((q11EdgeS004G002082P03AtanReduced - ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082P03AtanReduced * ((q11EdgeS004G002082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082P03AtanDown_exact : rdn q11EdgeS004G002082P03AtanRatio = q11EdgeS004G002082P03AtanDown := by
  have hBridge1 : q11EdgeS004G002082P03AtanRatio = N3.frac (35908992549966007841) (375794202097635968636) := rfl
  have hInt2 : 0 < (375794202097635968636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105063767961 : Int) * 375794202097635968636 ≤ (35908992549966007841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134217419306111720420 rfl
  have hInt4 : (35908992549966007841 : Int) * 1099511627776 < ((105063767961 : Int)+1) * 375794202097635968636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241576782791524248215 rfl
  have hBridge5 : (rdn q11EdgeS004G002082P03AtanRatio) = N3.frac (105063767961) 1099511627776 := root129_rdn_cert (105063767961 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105063767961 : Int) * 1099511627776 = (105063767961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082P03AtanRatio) = q11EdgeS004G002082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082P03AtanUp_exact : rup q11EdgeS004G002082P03AtanRatio = q11EdgeS004G002082P03AtanUp := by
  have hBridge1 : q11EdgeS004G002082P03AtanRatio = N3.frac (35908992549966007841) (375794202097635968636) := rfl
  have hInt2 : 0 < (375794202097635968636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105063767962 : Int)-1) * 375794202097635968636 < (35908992549966007841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134217419306111720419 rfl
  have hInt4 : (35908992549966007841 : Int) * 1099511627776 ≤ (105063767962 : Int) * 375794202097635968636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241576782791524248216 rfl
  have hBridge5 : (rup q11EdgeS004G002082P03AtanRatio) = N3.frac (105063767962) 1099511627776 := root129_rup_cert (105063767962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082P03AtanUp = N3.frac (52531883981) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105063767962 : Int) * 549755813888 = (52531883981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082P03AtanRatio) = q11EdgeS004G002082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082P03AtanH0 : Rat := ((991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G002082P03AtanH1 : Rat := ((817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G002082P03AtanH2 : Rat := ((135166183400374742797676559219036442067830023626640055952477985211777284077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G002082P03AtanH3 : Rat := ((15963200457494839844285649660218804502062473034535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G002082P03AtanH4 : Rat := ((13198838457717455270890247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082P03AtanP1 : Rat := ((11038395338162850097521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082P03AtanP2 : Rat := ((121846171641575341758563823668458599210345441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082P03AtanP3 : Rat := ((1344986213021355720377878681820818481490798728157109866658947751761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082P03AtanP4 : Rat := ((14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082P03AtanP5 : Rat := ((163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082P03AtanP6 : Rat := ((1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082P03AtanH6_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 6 0 = q11EdgeS004G002082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082P03AtanH5_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 5 1 = q11EdgeS004G002082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11038395338162850097521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH6)) = q11EdgeS004G002082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 5 0 q11EdgeS004G002082P03AtanH6 q11EdgeS004G002082P03AtanH5 q11EdgeS004G002082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c47e1c332218ee8 : q11EdgeS004G002082P03AtanH4 = N3.frac (13198838457717455270890247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanH4_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 4 2 = q11EdgeS004G002082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH4 = N3.frac (13198838457717455270890247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c47e1c332218ee8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11038395338162850097521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11038395338162850097521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH5) = N3.frac (-11038395338162850097521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11038395338162850097521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198838457717455270890247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH5)) = N3.frac (13198838457717455270890247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198838457717455270890247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198838457717455270890247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH5)) = q11EdgeS004G002082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 4 1 q11EdgeS004G002082P03AtanH5 q11EdgeS004G002082P03AtanH4 q11EdgeS004G002082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1eec587fb29c37c5 : q11EdgeS004G002082P03AtanH3 = N3.frac (15963200457494839844285649660218804502062473034535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanH3_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 3 3 = q11EdgeS004G002082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH3 = N3.frac (15963200457494839844285649660218804502062473034535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1eec587fb29c37c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH4 = N3.frac (13198838457717455270890247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c47e1c332218ee8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11038395338162850097521 : Int) * (13198838457717455270890247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16188221877870322279269071380044102021826419743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH4) = N3.frac (-16188221877870322279269071380044102021826419743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16188221877870322279269071380044102021826419743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15963200457494839844285649660218804502062473034535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH4)) = N3.frac (15963200457494839844285649660218804502062473034535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15963200457494839844285649660218804502062473034535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15963200457494839844285649660218804502062473034535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH4)) = q11EdgeS004G002082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 3 2 q11EdgeS004G002082P03AtanH4 q11EdgeS004G002082P03AtanH3 q11EdgeS004G002082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_848bc7ab983c1d36 : q11EdgeS004G002082P03AtanH2 = N3.frac (135166183400374742797676559219036442067830023626640055952477985211777284077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanH2_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 2 4 = q11EdgeS004G002082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH2 = N3.frac (135166183400374742797676559219036442067830023626640055952477985211777284077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_848bc7ab983c1d36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH3 = N3.frac (15963200457494839844285649660218804502062473034535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1eec587fb29c37c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11038395338162850097521 : Int) * (15963200457494839844285649660218804502062473034535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-176208117512170116047469667633656730177247286556520764577138457550887735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH3) = N3.frac (-176208117512170116047469667633656730177247286556520764577138457550887735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-176208117512170116047469667633656730177247286556520764577138457550887735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135166183400374742797676559219036442067830023626640055952477985211777284077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH3)) = N3.frac (135166183400374742797676559219036442067830023626640055952477985211777284077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135166183400374742797676559219036442067830023626640055952477985211777284077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135166183400374742797676559219036442067830023626640055952477985211777284077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH3)) = q11EdgeS004G002082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 2 3 q11EdgeS004G002082P03AtanH3 q11EdgeS004G002082P03AtanH2 q11EdgeS004G002082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b526a0f12869092d : q11EdgeS004G002082P03AtanH1 = N3.frac (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanH1_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 1 5 = q11EdgeS004G002082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH1 = N3.frac (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b526a0f12869092d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH2 = N3.frac (135166183400374742797676559219036442067830023626640055952477985211777284077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_848bc7ab983c1d36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11038395338162850097521 : Int) * (135166183400374742797676559219036442067830023626640055952477985211777284077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1492017768723961374499114406767839703014677828767132432474342208714741251683201959575671970473117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH2) = N3.frac (-1492017768723961374499114406767839703014677828767132432474342208714741251683201959575671970473117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1492017768723961374499114406767839703014677828767132432474342208714741251683201959575671970473117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH2)) = N3.frac (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH2)) = q11EdgeS004G002082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 1 4 q11EdgeS004G002082P03AtanH2 q11EdgeS004G002082P03AtanH1 q11EdgeS004G002082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5bba9c1956596f32 : q11EdgeS004G002082P03AtanH0 = N3.frac (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanH0_exact : hsum (-q11EdgeS004G002082P03AtanDown ^ 2) 0 6 = q11EdgeS004G002082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge8 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (-11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082P03AtanH0 = N3.frac (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bba9c1956596f32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082P03AtanH1 = N3.frac (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b526a0f12869092d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11038395338162850097521 : Int) * (817878955523378497598586013654974045012997207621009919132187992385410370670497005880113387559162409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3009357083276920741856343952816798011872629895629288133724694363541959491025378456043765799903186836762998836154242429363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH1) = N3.frac (-3009357083276920741856343952816798011872629895629288133724694363541959491025378456043765799903186836762998836154242429363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3009357083276920741856343952816798011872629895629288133724694363541959491025378456043765799903186836762998836154242429363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH1)) = N3.frac (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082P03AtanDown ^ 2)) * q11EdgeS004G002082P03AtanH1)) = q11EdgeS004G002082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082P03AtanDown ^ 2) 0 5 q11EdgeS004G002082P03AtanH1 q11EdgeS004G002082P03AtanH0 q11EdgeS004G002082P03AtanH1_exact hBridge33
theorem q11EdgeS004G002082P03AtanP0_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e205f1d79e201d6d : q11EdgeS004G002082P03AtanP1 = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP1_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP1 = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e205f1d79e201d6d
  have hBridge2 : q11EdgeS004G002082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP0 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11038395338162850097521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11038395338162850097521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP0 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 0 q11EdgeS004G002082P03AtanP0 q11EdgeS004G002082P03AtanP1 q11EdgeS004G002082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e11c2c14d28aaec : q11EdgeS004G002082P03AtanP2 = N3.frac (121846171641575341758563823668458599210345441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP2_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP2 = N3.frac (121846171641575341758563823668458599210345441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e11c2c14d28aaec
  have hBridge2 : q11EdgeS004G002082P03AtanP1 = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e205f1d79e201d6d
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11038395338162850097521 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (121846171641575341758563823668458599210345441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP1 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (121846171641575341758563823668458599210345441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121846171641575341758563823668458599210345441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (121846171641575341758563823668458599210345441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP1 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 1 q11EdgeS004G002082P03AtanP1 q11EdgeS004G002082P03AtanP2 q11EdgeS004G002082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b62b746f2d1f8a40 : q11EdgeS004G002082P03AtanP3 = N3.frac (1344986213021355720377878681820818481490798728157109866658947751761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP3_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP3 = N3.frac (1344986213021355720377878681820818481490798728157109866658947751761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b62b746f2d1f8a40
  have hBridge2 : q11EdgeS004G002082P03AtanP2 = N3.frac (121846171641575341758563823668458599210345441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e11c2c14d28aaec
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121846171641575341758563823668458599210345441 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1344986213021355720377878681820818481490798728157109866658947751761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP2 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (1344986213021355720377878681820818481490798728157109866658947751761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1344986213021355720377878681820818481490798728157109866658947751761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1344986213021355720377878681820818481490798728157109866658947751761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP2 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 2 q11EdgeS004G002082P03AtanP2 q11EdgeS004G002082P03AtanP3 q11EdgeS004G002082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_898c96c4a015069c : q11EdgeS004G002082P03AtanP4 = N3.frac (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP4_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP4 = N3.frac (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_898c96c4a015069c
  have hBridge2 : q11EdgeS004G002082P03AtanP3 = N3.frac (1344986213021355720377878681820818481490798728157109866658947751761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b62b746f2d1f8a40
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1344986213021355720377878681820818481490798728157109866658947751761 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP3 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP3 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 3 q11EdgeS004G002082P03AtanP3 q11EdgeS004G002082P03AtanP4 q11EdgeS004G002082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e7e6fb58c18c7e89 : q11EdgeS004G002082P03AtanP5 = N3.frac (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP5_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP5 = N3.frac (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7e6fb58c18c7e89
  have hBridge2 : q11EdgeS004G002082P03AtanP4 = N3.frac (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_898c96c4a015069c
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14846489543708239014213735898859676827737899190344586590026498609419124638039522549484481 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP4 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP4 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 4 q11EdgeS004G002082P03AtanP4 q11EdgeS004G002082P03AtanP5 q11EdgeS004G002082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_88bb221befe54d4a : q11EdgeS004G002082P03AtanP6 = N3.frac (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanP6_exact : (q11EdgeS004G002082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G002082P03AtanP6 = N3.frac (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88bb221befe54d4a
  have hBridge2 : q11EdgeS004G002082P03AtanP5 = N3.frac (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e7e6fb58c18c7e89
  have hBridge3 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105063767961 : Int) * (105063767961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11038395338162850097521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082P03AtanDown ^ 2) = (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanDown) := pow_two q11EdgeS004G002082P03AtanDown
  have hBridge10 : (q11EdgeS004G002082P03AtanDown ^ 2) = N3.frac (11038395338162850097521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163881420967352525036724011596971780007755692472705320029861102414455792437094478506442559447185404279126071601 : Int) * (11038395338162850097521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082P03AtanP5 * (q11EdgeS004G002082P03AtanDown ^ 2)) = N3.frac (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082P03AtanP5 * (q11EdgeS004G002082P03AtanDown ^ 2)) = q11EdgeS004G002082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082P03AtanDown ^ 2) 5 q11EdgeS004G002082P03AtanP5 q11EdgeS004G002082P03AtanP6 q11EdgeS004G002082P03AtanP5_exact hBridge19
def q11EdgeS004G002082P03AtanSeries : QI := ⟨((1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711 : Rat) / (5005 * 2 ^ 520)), ((1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G002082P03AtanShifted : QI := ⟨((557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711 : Rat) / (477313995361328125 * 2 ^ 520)), ((557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082P03AtanPositive : QI := ⟨((2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082P03AtanValue : QI := ⟨((676503099633 : Rat) / 549755813888), ((338251549817 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5778c4c0958f701a : q11EdgeS004G002082P03AtanSeries.lo = N3.frac (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7261fa0ecbe3dda8 : q11EdgeS004G002082P03AtanSeries.hi = N3.frac (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanSeries_exact : atser q11EdgeS004G002082P03AtanRatio = q11EdgeS004G002082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082P03AtanRatio q11EdgeS004G002082P03AtanDown q11EdgeS004G002082P03AtanUp q11EdgeS004G002082P03AtanH0 q11EdgeS004G002082P03AtanP6 q11EdgeS004G002082P03AtanSeries
    q11EdgeS004G002082P03AtanDown_exact q11EdgeS004G002082P03AtanUp_exact q11EdgeS004G002082P03AtanH0_exact q11EdgeS004G002082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03AtanDown = N3.frac (105063767961) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082P03AtanUp = N3.frac (52531883981) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G002082P03AtanH0 = N3.frac (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bba9c1956596f32
  have hBridge7 : q11EdgeS004G002082P03AtanP6 = N3.frac (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_88bb221befe54d4a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105063767961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105063767961 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G002082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (105063767961 : Int) * (991156845980182886275672537268342773605064100343621764306079157904607374985458481476369695212949878266059722373353542520397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (104134672879018550368010510934781289957053610093033497411403332827787948218281525647032722362505658492468495693202096800780337517600517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) = N3.frac (104134672879018550368010510934781289957053610093033497411403332827787948218281525647032722362505658492468495693202096800780337517600517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105063767961 : Int) * (1808987913217527667954316021264087330750101228956220069520939760676827758204998044169580921249264033049109462410556087602876478601121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) = N3.frac (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat)) = N3.frac (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((104134672879018550368010510934781289957053610093033497411403332827787948218281525647032722362505658492468495693202096800780337517600517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) - ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat))) = N3.frac (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((104134672879018550368010510934781289957053610093033497411403332827787948218281525647032722362505658492468495693202096800780337517600517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (190059086358539931824049714006554813220368495596317239611799303446409103897613728383091678844745290610294671876392116504884603063892958618484281 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1636584231887467533355240340074417806643546333844143358358351498935051141249541622361502248785573735978641481831733396411547182431022084735343431871724385457081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) + ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat))) = N3.frac (1636584231887467533355240340074417806643546333844143358358351498935051141249541622361502248785573735978641481831733396411547182431022084735343431871724385457081) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52531883981 : Int) * 1099511627776 - (105063767961 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G002082P03AtanUp - q11EdgeS004G002082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1636584231887467533355240340074417806643546333844143358358351498935051141249541622361502248785573735978641481831733396411547182431022084735343431871724385457081 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) + ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P03AtanUp - q11EdgeS004G002082P03AtanDown)) = N3.frac (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G002082P03AtanSeries.lo = N3.frac (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5778c4c0958f701a
  have hBridge52 : q11EdgeS004G002082P03AtanSeries.hi = N3.frac (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7261fa0ecbe3dda8
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) - ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat))) = q11EdgeS004G002082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanH0) + ((q11EdgeS004G002082P03AtanDown * q11EdgeS004G002082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G002082P03AtanUp - q11EdgeS004G002082P03AtanDown)) = q11EdgeS004G002082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_010e6e93d9233bff : q11EdgeS004G002082P03AtanShifted.lo = N3.frac (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24aa6f248aa17b0d : q11EdgeS004G002082P03AtanShifted.hi = N3.frac (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanShifted_exact : atanS q11EdgeS004G002082P03AtanReduced = q11EdgeS004G002082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082P03AtanReduced q11EdgeS004G002082P03AtanRatio q11EdgeS004G002082P03AtanIndex q11EdgeS004G002082P03AtanSeries q11EdgeS004G002082P03AtanShifted
    q11EdgeS004G002082P03AtanIndex_exact q11EdgeS004G002082P03AtanRatio_exact q11EdgeS004G002082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082P03AtanSeries.lo = N3.frac (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5778c4c0958f701a
  have hBridge9 : q11EdgeS004G002082P03AtanSeries.hi = N3.frac (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7261fa0ecbe3dda8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1636584231887321187858744264326913288363761286637963674616742334660550055785887887351501086214718755385931027957963469514202360501313323590984234293588152560711 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082P03AtanSeries.lo) = N3.frac (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1636584231903091884849571881192482700778661131204415092062389679545101221832466607914295175714275868024474259147388330201809822578613801853618269739682367787961 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082P03AtanSeries.hi) = N3.frac (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082P03AtanShifted.lo = N3.frac (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010e6e93d9233bff
  have hBridge21 : q11EdgeS004G002082P03AtanShifted.hi = N3.frac (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24aa6f248aa17b0d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082P03AtanSeries.lo) = q11EdgeS004G002082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082P03AtanSeries.hi) = q11EdgeS004G002082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73d80c132b8fe2a6 : q11EdgeS004G002082P03AtanPositive.lo = N3.frac (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29982f07f80d83ea : q11EdgeS004G002082P03AtanPositive.hi = N3.frac (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082P03AtanPositive_exact : atanP q11EdgeS004G002082P03AtanMagnitude = q11EdgeS004G002082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082P03AtanMagnitude q11EdgeS004G002082P03AtanReduced q11EdgeS004G002082P03AtanShifted q11EdgeS004G002082P03AtanPositive
    q11EdgeS004G002082P03AtanReduced_exact q11EdgeS004G002082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03AtanMagnitude = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30554716017500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30554716017499999999 rfl
  have hInt7 : (1 : Int) * 30554716017500000000 < (86309871520033992159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55755155502533992158 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082P03AtanShifted.lo = N3.frac (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010e6e93d9233bff
  have hBridge24 : q11EdgeS004G002082P03AtanShifted.hi = N3.frac (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24aa6f248aa17b0d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (557433217794865107045438099990722216808503403712165050940796578636799417456840985470516532828061153907414088782293203239276717985330024552588758264139880432254644381295455337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P03AtanShifted.hi) = N3.frac (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (557433217793361096174963672848147609527926291698743630795944811233981842991985981143122263539763273622206660594833692365933361841777736501259161649680575905970242200471458711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P03AtanShifted.lo) = N3.frac (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082P03AtanPositive.lo = N3.frac (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d80c132b8fe2a6
  have hBridge46 : q11EdgeS004G002082P03AtanPositive.hi = N3.frac (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29982f07f80d83ea
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082P03AtanShifted.hi) = q11EdgeS004G002082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082P03AtanShifted.lo) = q11EdgeS004G002082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082P03AtanValue_exact : atanI q11EdgeS004G002082P03AtanArgument = q11EdgeS004G002082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082P03AtanArgument q11EdgeS004G002082P03AtanMagnitude q11EdgeS004G002082P03AtanPositive q11EdgeS004G002082P03AtanValue
    q11EdgeS004G002082P03AtanMagnitude_exact q11EdgeS004G002082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03AtanArgument = N3.frac (86309871520033992159) (30554716017500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30554716017500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30554716017499999999 rfl
  have hInt7 : (0 : Int) * 30554716017500000000 ≤ (86309871520033992159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86309871520033992159 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082P03AtanPositive.lo = N3.frac (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d80c132b8fe2a6
  have hBridge10 : q11EdgeS004G002082P03AtanPositive.hi = N3.frac (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29982f07f80d83ea
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1353006199266 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1464320790998608349594395630128740038682045025604655444137261773854667296972871229551364841593621214218227285886987878680620162050635998324362246425758699030328577462766665728 rfl
  have hInt13 : (2016052668700745662951558414216544278405878020058049011046734790993491377452570309263773016916370774035550002995246029472970972621306874937089438622372891139243680033387434903 : Int) * 1099511627776 < ((1353006199266 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174011208253410656347205813133473337002384318439898482999125555877447668127668385167711839615493816435791499518855936859493074850579640898828681632723988969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G002082P03AtanPositive.lo) = N3.frac (1353006199266) 1099511627776 := root129_rdn_cert (1353006199266 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1353006199268 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1479666241141550845241596227844505933951021785548799631143798732223082900074027505047094257522024137344430066937810606980881919472723122393879524148518677379257458715938258943 rfl
  have hInt17 : (2016052668702249673830224501355378980716163139287781498070008705116531721553107250239827861030171352394352814588751115499584422691888382066119601421338273861644036854503844969 : Int) * 1099511627776 ≤ (1353006199268 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158665758110468160700005215417707441733407558495754295992588597509032065026512109671982423687090893309588718468033208559231317428492516829311403909964010620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G002082P03AtanPositive.hi) = N3.frac (1353006199268) 1099511627776 := root129_rup_cert (1353006199268 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082P03AtanValue.lo = N3.frac (676503099633) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G002082P03AtanValue.hi = N3.frac (338251549817) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1353006199266 : Int) * 549755813888 = (676503099633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082P03AtanPositive.lo) = q11EdgeS004G002082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1353006199268 : Int) * 274877906944 = (338251549817 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082P03AtanPositive.hi) = q11EdgeS004G002082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082P03 : EV := ⟨⟨((-49970059425 : Rat) / 1099511627776), ((-24985029653 : Rat) / 549755813888)⟩, ⟨((1179043903417 : Rat) / 2199023255552), ((589521951781 : Rat) / 1099511627776)⟩, ⟨((676503099633 : Rat) / 549755813888), ((338251549817 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G002082P03AtU_exact : edge q11EdgeS004G002082P03U q11EdgeS004G002082Y = q11EdgeS004G002082P03 := by
  refine q11Edge082_exact q11EdgeS004G002082P03U q11EdgeS004G002082Y q11EdgeS004G002082P03LogArgument q11EdgeS004G002082P03AtanArgument q11EdgeS004G002082P03LogValue q11EdgeS004G002082P03AtanValue q11EdgeS004G002082P03
    q11EdgeS004G002082P03LogArgument_exact q11EdgeS004G002082P03AtanArgument_exact q11EdgeS004G002082P03LogValue_exact q11EdgeS004G002082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082P03U = N3.frac (86309871520033992159) (53560537254858111250) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (53560537254858111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53560537254858111249 rfl
  have hInt18 : (0 : Int) * 53560537254858111250 ≤ (86309871520033992159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86309871520033992159 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082P03LogValue.lo = N3.frac (1179043903417) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G002082P03LogValue.hi = N3.frac (589521951781) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1179043903417 : Int) * (2199023255552 : Int) = (1179043903417 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) = N3.frac (1179043903417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (589521951781 : Int) * (1099511627776 : Int) = (589521951781 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) = N3.frac (589521951781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082P03AtanValue.lo = N3.frac (676503099633) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G002082P03AtanValue.hi = N3.frac (338251549817) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1179043903417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1019979352135 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1019979352135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23556173400658452985761759232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86309871520033992159 : Int) * (-1019979352135 : Int) * (23556173400658452985761759232000 : Int) = (-17606857367171871799102897981893 : Int) * 53560537254858111250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) - (1 : Rat))) = N3.frac (-17606857367171871799102897981893) (23556173400658452985761759232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (676503099633 : Int) * (184032604692644163951263744 : Int) = (129189750589030146697359375 : Int) * 42848429803886489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.lo) = N3.frac (129189750589030146697359375) (184032604692644163951263744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23556173400658452985761759232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184032604692644163951263744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23556173400658452985761759232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17606857367171871799102897981893 : Int) * 184032604692644163951263744 + (129189750589030146697359375 : Int) * 23556173400658452985761759232000) * (23556173400658452985761759232000 : Int) = (-1070569291776013021840897981893 : Int) * 23556173400658452985761759232000 * 184032604692644163951263744 := rfl
  have hBridge57 : ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.lo)) = N3.frac (-1070569291776013021840897981893) (23556173400658452985761759232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((589521951781 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-509989675995 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) - (1 : Rat)) = N3.frac (-509989675995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (53560537254858111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11778086700329226492880879616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86309871520033992159 : Int) * (-509989675995 : Int) * (11778086700329226492880879616000 : Int) = (-8803428682334442762510956104641 : Int) * 53560537254858111250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) - (1 : Rat))) = N3.frac (-8803428682334442762510956104641) (11778086700329226492880879616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (338251549817 : Int) * (92016302346322081975631872 : Int) = (64594875294610556836234375 : Int) * 42848429803886489 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.hi) = N3.frac (64594875294610556836234375) (92016302346322081975631872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11778086700329226492880879616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (92016302346322081975631872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (287270407325103085192216576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8803428682334442762510956104641 : Int) * 92016302346322081975631872 + (64594875294610556836234375 : Int) * 11778086700329226492880879616000) * (287270407325103085192216576000 : Int) = (-13055723039616865548120880601 : Int) * 11778086700329226492880879616000 * 92016302346322081975631872 := rfl
  have hBridge77 : ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.hi)) = N3.frac (-13055723039616865548120880601) (287270407325103085192216576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23556173400658452985761759232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-49970059425 : Int) * 23556173400658452985761759232000 ≤ (-1070569291776013021840897981893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8863662191425407554856557740032 rfl
  have hInt80 : (-1070569291776013021840897981893 : Int) * 1099511627776 < ((-49970059425 : Int)+1) * 23556173400658452985761759232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14692511209233045430905201491967 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.lo))) = N3.frac (-49970059425) 1099511627776 := root129_rdn_cert (-49970059425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (287270407325103085192216576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-49970059306 : Int)-1) * 287270407325103085192216576000 < (-13055723039616865548120880601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99682022746411909888421658623 rfl
  have hInt84 : (-13055723039616865548120880601 : Int) * 1099511627776 ≤ (-49970059306 : Int) * 287270407325103085192216576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187588384578691175303794917376 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.hi))) = N3.frac (-49970059306) 1099511627776 := root129_rup_cert (-49970059306 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082P03.g.lo = N3.frac (-49970059425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-49970059425 : Int) * 1099511627776 = (-49970059425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.lo))) = q11EdgeS004G002082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082P03.g.hi = N3.frac (-24985029653) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-49970059306 : Int) * 549755813888 = (-24985029653 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082P03AtanValue.hi))) = q11EdgeS004G002082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082P03.l.lo = N3.frac (1179043903417) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1179043903417 : Int) * 2199023255552 = (1179043903417 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.lo) = q11EdgeS004G002082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082P03.l.hi = N3.frac (589521951781) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (589521951781 : Int) * 1099511627776 = (589521951781 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082P03LogValue.hi) = q11EdgeS004G002082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082P03.a.lo = N3.frac (676503099633) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (676503099633 : Int) * 549755813888 = (676503099633 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G002082P03AtanValue.lo = q11EdgeS004G002082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082P03.a.hi = N3.frac (338251549817) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (338251549817 : Int) * 274877906944 = (338251549817 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G002082P03AtanValue.hi = q11EdgeS004G002082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082P03_exact : edge (q11EdgeS004G002082X - pinnedEdge 3) q11EdgeS004G002082Y = q11EdgeS004G002082P03 := by
  rw [q11EdgeS004G002082P03U_exact]
  exact q11EdgeS004G002082P03AtU_exact

end Li2Lean.P0.Q11Data
end
