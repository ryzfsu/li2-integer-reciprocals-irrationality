/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P03U : Rat := ((555691165303977862431 : Rat) / 313785261475776751250)
def q11EdgeS002G003082P03LogArgument : Rat := ((310898933604743119243800847578119961229761 : Rat) / 98461190319421585363790169530004376562500)
def q11EdgeS002G003082P03AtanArgument : Rat := ((185230388434659287477 : Rat) / 15298011518750000000)
theorem q11EdgeS002G003082P03U_exact : q11EdgeS002G003082X - pinnedEdge 3 = q11EdgeS002G003082P03U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (20 : Int) * 1255141045903107005000) * (313785261475776751250 : Int) = (555691165303977862431 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 3) = N3.frac (555691165303977862431) (313785261475776751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P03U = N3.frac (555691165303977862431) (313785261475776751250) := rfl
  have hInt9 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555691165303977862431 : Int) * 313785261475776751250 = (555691165303977862431 : Int) * 313785261475776751250 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 3) = q11EdgeS002G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P03LogArgument_exact : q11EdgeS002G003082P03U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P03LogArgument := by
  have hBridge1 : q11EdgeS002G003082P03U = N3.frac (555691165303977862431) (313785261475776751250) := rfl
  have hInt2 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555691165303977862431 : Int) * (555691165303977862431 : Int) * (98461190319421585363790169530004376562500 : Int) = (308792671196892850109386785078119961229761 : Int) * 313785261475776751250 * 313785261475776751250 := rfl
  have hBridge6 : (q11EdgeS002G003082P03U * q11EdgeS002G003082P03U) = N3.frac (308792671196892850109386785078119961229761) (98461190319421585363790169530004376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03U ^ 2) = (q11EdgeS002G003082P03U * q11EdgeS002G003082P03U) := pow_two q11EdgeS002G003082P03U
  have hBridge8 : (q11EdgeS002G003082P03U ^ 2) = N3.frac (308792671196892850109386785078119961229761) (98461190319421585363790169530004376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308792671196892850109386785078119961229761 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 98461190319421585363790169530004376562500) * (98461190319421585363790169530004376562500 : Int) = (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P03U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P03LogArgument = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := rfl
  have hInt23 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 = (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 := rfl
  have hBridge26 : ((q11EdgeS002G003082P03U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P03AtanArgument_exact : q11EdgeS002G003082P03U / q11EdgeS002G003082Y = q11EdgeS002G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P03U = N3.frac (555691165303977862431) (313785261475776751250) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555691165303977862431 : Int) * 251028209180621401 * (15298011518750000000 : Int) = (185230388434659287477 : Int) * 313785261475776751250 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P03U / q11EdgeS002G003082Y) = N3.frac (185230388434659287477) (15298011518750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P03AtanArgument = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hInt10 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (185230388434659287477 : Int) * 15298011518750000000 = (185230388434659287477 : Int) * 15298011518750000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P03U / q11EdgeS002G003082Y) = q11EdgeS002G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P03LogK : Int := 2
def q11EdgeS002G003082P03LogDown : Rat := ((433974278917 : Rat) / 549755813888)
def q11EdgeS002G003082P03LogUp : Rat := ((867948557835 : Rat) / 1099511627776)
def q11EdgeS002G003082P03LogY : Rat := ((-115781534971 : Rat) / 983730092805)
theorem q11EdgeS002G003082P03LogK_exact : logRed q11EdgeS002G003082P03LogArgument = q11EdgeS002G003082P03LogK := by
  have hBridge1 : q11EdgeS002G003082P03LogArgument = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := rfl
  have hInt2 : (98461190319421585363790169530004376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6508680232634438978774669105018070349341 : Int) * 310898933604743119243800847578119961229761 + (-20551668499392216462664568218838586653831 : Int) * 98461190319421585363790169530004376562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P03LogArgument.num = (310898933604743119243800847578119961229761 : Int) ∧ q11EdgeS002G003082P03LogArgument.den = (98461190319421585363790169530004376562500 : Nat) := N3.canonical hInt2 (6508680232634438978774669105018070349341) (-20551668499392216462664568218838586653831) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 310898933604743119243800847578119961229761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (310898933604743119243800847578119961229761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 310898933604743119243800847578119961229761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98461190319421585363790169530004376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98461190319421585363790169530004376562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98461190319421585363790169530004376562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196922380638843170727580339060008753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310898933604743119243800847578119961229761 : Int) * 1 * (196922380638843170727580339060008753125000 : Int) = (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (310898933604743119243800847578119961229761) (196922380638843170727580339060008753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196922380638843170727580339060008753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196922380638843170727580339060008753124999 rfl
  have hInt41 : (4 : Int) * 196922380638843170727580339060008753125000 < (310898933604743119243800847578119961229761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145007278258856674821081186494324871189282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 310898933604743119243800847578119961229761 : Int) - (Nat.log2 98461190319421585363790169530004376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G003082P03LogDown_exact : rdn (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK) = q11EdgeS002G003082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogArgument = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := rfl
  have hInt10 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310898933604743119243800847578119961229761 : Int) * 1 * (393844761277686341455160678120017506250000 : Int) = (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK) = N3.frac (310898933604743119243800847578119961229761) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393844761277686341455160678120017506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867948557834 : Int) * 393844761277686341455160678120017506250000 ≤ (310898933604743119243800847578119961229761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129787163880740566772472977011946382941536 rfl
  have hInt18 : (310898933604743119243800847578119961229761 : Int) * 1099511627776 < ((867948557834 : Int)+1) * 393844761277686341455160678120017506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264057597396945774682687701108071123308463 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK)) = N3.frac (867948557834) 1099511627776 := root129_rdn_cert (867948557834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P03LogDown = N3.frac (433974278917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867948557834 : Int) * 549755813888 = (433974278917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK)) = q11EdgeS002G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P03LogUp_exact : rup (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK) = q11EdgeS002G003082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogArgument = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := rfl
  have hInt10 : (98461190319421585363790169530004376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310898933604743119243800847578119961229761 : Int) * 1 * (393844761277686341455160678120017506250000 : Int) = (310898933604743119243800847578119961229761 : Int) * 98461190319421585363790169530004376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK) = N3.frac (310898933604743119243800847578119961229761) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393844761277686341455160678120017506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867948557835 : Int)-1) * 393844761277686341455160678120017506250000 < (310898933604743119243800847578119961229761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129787163880740566772472977011946382941535 rfl
  have hInt18 : (310898933604743119243800847578119961229761 : Int) * 1099511627776 ≤ (867948557835 : Int) * 393844761277686341455160678120017506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264057597396945774682687701108071123308464 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK)) = N3.frac (867948557835) 1099511627776 := root129_rup_cert (867948557835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P03LogUp = N3.frac (867948557835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867948557835 : Int) * 1099511627776 = (867948557835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P03LogArgument / pow2z q11EdgeS002G003082P03LogK)) = q11EdgeS002G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P03LogY_exact : logCoordinate q11EdgeS002G003082P03LogDown = q11EdgeS002G003082P03LogY := by
  have hBridge1 : q11EdgeS002G003082P03LogDown = N3.frac (433974278917) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433974278917 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115781534971 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P03LogDown - (1 : Rat)) = N3.frac (-115781534971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433974278917 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983730092805 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P03LogDown + (1 : Rat)) = N3.frac (983730092805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115781534971 : Int) * 549755813888 * (983730092805 : Int) = (-115781534971 : Int) * 549755813888 * (983730092805 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P03LogDown - (1 : Rat)) / (q11EdgeS002G003082P03LogDown + (1 : Rat))) = N3.frac (-115781534971) (983730092805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P03LogDown = ((q11EdgeS002G003082P03LogDown - (1 : Rat)) / (q11EdgeS002G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P03LogDown = N3.frac (-115781534971) (983730092805) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt23 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115781534971 : Int) * 983730092805 = (-115781534971 : Int) * 983730092805 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P03LogDown = q11EdgeS002G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P03LogH0 : Rat := ((65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732 : Rat) / 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125)
def q11EdgeS002G003082P03LogH1 : Rat := ((22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927 : Rat) / 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125)
def q11EdgeS002G003082P03LogH2 : Rat := ((14096096947952660222756880744081281900685225636814270971876516712317487072 : Rat) / 69782490714580952019528213119206961918977910254864879465951654753481203125)
def q11EdgeS002G003082P03LogH3 : Rat := ((10413652825849836228223843631297565768495962276167 : Rat) / 72109843448057076490981733920573383389044604848125)
def q11EdgeS002G003082P03LogH4 : Rat := ((1196180236105960122687316 : Rat) / 10644973850391473040448275)
def q11EdgeS002G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P03LogP1 : Rat := ((13405363840240895970841 : Rat) / 967724895490133912768025)
def q11EdgeS002G003082P03LogP2 : Rat := ((179703779689238141873485302447647427922247281 : Rat) / 936491473351390603778983557410043940117462400625)
def q11EdgeS002G003082P03LogP3 : Rat := ((2408994550200729340691645927669416459867370572981525370218967533321 : Rat) / 906266113176376000253613157392298206739972860452790642414956555240015625)
def q11EdgeS002G003082P03LogP4 : Rat := ((32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961 : Rat) / 877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625)
def q11EdgeS002G003082P03LogP5 : Rat := ((432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201 : Rat) / 848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625)
def q11EdgeS002G003082P03LogP6 : Rat := ((5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041 : Rat) / 821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625)
theorem q11EdgeS002G003082P03LogH6_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 6 0 = q11EdgeS002G003082P03LogH6 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P03LogH5_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 5 1 = q11EdgeS002G003082P03LogH5 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 967724895490133912768025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH6)) = q11EdgeS002G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 5 0 q11EdgeS002G003082P03LogH6 q11EdgeS002G003082P03LogH5 q11EdgeS002G003082P03LogH6_exact hBridge32
theorem q11EdgeS002G003082P03LogH4_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 4 2 = q11EdgeS002G003082P03LogH4 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH4 = N3.frac (1196180236105960122687316) (10644973850391473040448275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (1 : Int) * (10644973850391473040448275 : Int) = (13405363840240895970841 : Int) * 967724895490133912768025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH5) = N3.frac (13405363840240895970841) (10644973850391473040448275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10644973850391473040448275 + (13405363840240895970841 : Int) * 9) * (10644973850391473040448275 : Int) = (1196180236105960122687316 : Int) * 9 * 10644973850391473040448275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH5)) = N3.frac (1196180236105960122687316) (10644973850391473040448275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1196180236105960122687316 : Int) * 10644973850391473040448275 = (1196180236105960122687316 : Int) * 10644973850391473040448275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH5)) = q11EdgeS002G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 4 1 q11EdgeS002G003082P03LogH5 q11EdgeS002G003082P03LogH4 q11EdgeS002G003082P03LogH5_exact hBridge32
theorem q11EdgeS002G003082P03LogH3_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 3 3 = q11EdgeS002G003082P03LogH3 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH3 = N3.frac (10413652825849836228223843631297565768495962276167) (72109843448057076490981733920573383389044604848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH4 = N3.frac (1196180236105960122687316) (10644973850391473040448275) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10644973850391473040448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10301406206865296641568819131510483341292086406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (1196180236105960122687316 : Int) * (10301406206865296641568819131510483341292086406875 : Int) = (16035231283505655236432071398154632457696552756 : Int) * 967724895490133912768025 * 10644973850391473040448275 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH4) = N3.frac (16035231283505655236432071398154632457696552756) (10301406206865296641568819131510483341292086406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10301406206865296641568819131510483341292086406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72109843448057076490981733920573383389044604848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10301406206865296641568819131510483341292086406875 + (16035231283505655236432071398154632457696552756 : Int) * 7) * (72109843448057076490981733920573383389044604848125 : Int) = (10413652825849836228223843631297565768495962276167 : Int) * 7 * 10301406206865296641568819131510483341292086406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH4)) = N3.frac (10413652825849836228223843631297565768495962276167) (72109843448057076490981733920573383389044604848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72109843448057076490981733920573383389044604848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72109843448057076490981733920573383389044604848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10413652825849836228223843631297565768495962276167 : Int) * 72109843448057076490981733920573383389044604848125 = (10413652825849836228223843631297565768495962276167 : Int) * 72109843448057076490981733920573383389044604848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH4)) = q11EdgeS002G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 3 2 q11EdgeS002G003082P03LogH4 q11EdgeS002G003082P03LogH3 q11EdgeS002G003082P03LogH4_exact hBridge32
theorem q11EdgeS002G003082P03LogH2_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 2 4 = q11EdgeS002G003082P03LogH2 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH2 = N3.frac (14096096947952660222756880744081281900685225636814270971876516712317487072) (69782490714580952019528213119206961918977910254864879465951654753481203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH3 = N3.frac (10413652825849836228223843631297565768495962276167) (72109843448057076490981733920573383389044604848125) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72109843448057076490981733920573383389044604848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (10413652825849836228223843631297565768495962276167 : Int) * (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) = (139598805036469818851238120239889516889643585841295078686185761621246447 : Int) * 967724895490133912768025 * 72109843448057076490981733920573383389044604848125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH3) = N3.frac (139598805036469818851238120239889516889643585841295078686185761621246447) (69782490714580952019528213119206961918977910254864879465951654753481203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69782490714580952019528213119206961918977910254864879465951654753481203125 + (139598805036469818851238120239889516889643585841295078686185761621246447 : Int) * 5) * (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) = (14096096947952660222756880744081281900685225636814270971876516712317487072 : Int) * 5 * 69782490714580952019528213119206961918977910254864879465951654753481203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH3)) = N3.frac (14096096947952660222756880744081281900685225636814270971876516712317487072) (69782490714580952019528213119206961918977910254864879465951654753481203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14096096947952660222756880744081281900685225636814270971876516712317487072 : Int) * 69782490714580952019528213119206961918977910254864879465951654753481203125 = (14096096947952660222756880744081281900685225636814270971876516712317487072 : Int) * 69782490714580952019528213119206961918977910254864879465951654753481203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH3)) = q11EdgeS002G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 2 3 q11EdgeS002G003082P03LogH3 q11EdgeS002G003082P03LogH2 q11EdgeS002G003082P03LogH3_exact hBridge32
theorem q11EdgeS002G003082P03LogH1_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 1 5 = q11EdgeS002G003082P03LogH1 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH1 = N3.frac (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927) (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH2 = N3.frac (14096096947952660222756880744081281900685225636814270971876516712317487072) (69782490714580952019528213119206961918977910254864879465951654753481203125) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69782490714580952019528213119206961918977910254864879465951654753481203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (14096096947952660222756880744081281900685225636814270971876516712317487072 : Int) * (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) = (188963308314614646341297347369569132520650513842072370055280630356630361895639359031230906467552 : Int) * 967724895490133912768025 * 69782490714580952019528213119206961918977910254864879465951654753481203125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH2) = N3.frac (188963308314614646341297347369569132520650513842072370055280630356630361895639359031230906467552) (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 + (188963308314614646341297347369569132520650513842072370055280630356630361895639359031230906467552 : Int) * 3) * (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) = (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927 : Int) * 3 * 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH2)) = N3.frac (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927) (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927 : Int) * 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 = (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927 : Int) * 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH2)) = q11EdgeS002G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 1 4 q11EdgeS002G003082P03LogH2 q11EdgeS002G003082P03LogH1 q11EdgeS002G003082P03LogH2_exact hBridge32
theorem q11EdgeS002G003082P03LogH0_exact : hsum (q11EdgeS002G003082P03LogY ^ 2) 0 6 = q11EdgeS002G003082P03LogH0 := by
  have hBridge1 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt2 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge6 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge8 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P03LogH0 = N3.frac (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732) (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P03LogH1 = N3.frac (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927) (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125) := rfl
  have hInt19 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13405363840240895970841 : Int) * (22699047819584311972585934972504195423052878238032450984388804330002231221111957433419656249826927 : Int) * (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) = (304288994848554488710247611018688244154989649137425042987928270835794424684900350803288993358137388174994230817888635607 : Int) * 967724895490133912768025 * 67530253533809091978733912875403878871596683172571135843000571098936802577648954223165276030078125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH1) = N3.frac (304288994848554488710247611018688244154989649137425042987928270835794424684900350803288993358137388174994230817888635607) (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 + (304288994848554488710247611018688244154989649137425042987928270835794424684900350803288993358137388174994230817888635607 : Int) * 1) * (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) = (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732 : Int) * 1 * 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH1)) = N3.frac (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732) (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732 : Int) * 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 = (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732 : Int) * 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P03LogY ^ 2) * q11EdgeS002G003082P03LogH1)) = q11EdgeS002G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 0 5 q11EdgeS002G003082P03LogH1 q11EdgeS002G003082P03LogH0 q11EdgeS002G003082P03LogH1_exact hBridge32
theorem q11EdgeS002G003082P03LogP0_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P03LogP0 := by
  have hBridge1 : q11EdgeS002G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P03LogP1_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P03LogP1 := by
  have hBridge1 : q11EdgeS002G003082P03LogP1 = N3.frac (13405363840240895970841) (967724895490133912768025) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13405363840240895970841 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 1 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP0 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13405363840240895970841 : Int) * 967724895490133912768025 = (13405363840240895970841 : Int) * 967724895490133912768025 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP0 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 0 q11EdgeS002G003082P03LogP0 q11EdgeS002G003082P03LogP1 q11EdgeS002G003082P03LogP0_exact hBridge19
theorem q11EdgeS002G003082P03LogP2_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P03LogP2 := by
  have hBridge1 : q11EdgeS002G003082P03LogP2 = N3.frac (179703779689238141873485302447647427922247281) (936491473351390603778983557410043940117462400625) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP1 = N3.frac (13405363840240895970841) (967724895490133912768025) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (936491473351390603778983557410043940117462400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13405363840240895970841 : Int) * (13405363840240895970841 : Int) * (936491473351390603778983557410043940117462400625 : Int) = (179703779689238141873485302447647427922247281 : Int) * 967724895490133912768025 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP1 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (179703779689238141873485302447647427922247281) (936491473351390603778983557410043940117462400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936491473351390603778983557410043940117462400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936491473351390603778983557410043940117462400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179703779689238141873485302447647427922247281 : Int) * 936491473351390603778983557410043940117462400625 = (179703779689238141873485302447647427922247281 : Int) * 936491473351390603778983557410043940117462400625 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP1 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 1 q11EdgeS002G003082P03LogP1 q11EdgeS002G003082P03LogP2 q11EdgeS002G003082P03LogP1_exact hBridge19
theorem q11EdgeS002G003082P03LogP3_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P03LogP3 := by
  have hBridge1 : q11EdgeS002G003082P03LogP3 = N3.frac (2408994550200729340691645927669416459867370572981525370218967533321) (906266113176376000253613157392298206739972860452790642414956555240015625) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP2 = N3.frac (179703779689238141873485302447647427922247281) (936491473351390603778983557410043940117462400625) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (936491473351390603778983557410043940117462400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (906266113176376000253613157392298206739972860452790642414956555240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179703779689238141873485302447647427922247281 : Int) * (13405363840240895970841 : Int) * (906266113176376000253613157392298206739972860452790642414956555240015625 : Int) = (2408994550200729340691645927669416459867370572981525370218967533321 : Int) * 936491473351390603778983557410043940117462400625 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP2 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (2408994550200729340691645927669416459867370572981525370218967533321) (906266113176376000253613157392298206739972860452790642414956555240015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (906266113176376000253613157392298206739972860452790642414956555240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (906266113176376000253613157392298206739972860452790642414956555240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2408994550200729340691645927669416459867370572981525370218967533321 : Int) * 906266113176376000253613157392298206739972860452790642414956555240015625 = (2408994550200729340691645927669416459867370572981525370218967533321 : Int) * 906266113176376000253613157392298206739972860452790642414956555240015625 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP2 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 2 q11EdgeS002G003082P03LogP2 q11EdgeS002G003082P03LogP3 q11EdgeS002G003082P03LogP2_exact hBridge19
theorem q11EdgeS002G003082P03LogP4_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P03LogP4 := by
  have hBridge1 : q11EdgeS002G003082P03LogP4 = N3.frac (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961) (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP3 = N3.frac (2408994550200729340691645927669416459867370572981525370218967533321) (906266113176376000253613157392298206739972860452790642414956555240015625) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (906266113176376000253613157392298206739972860452790642414956555240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2408994550200729340691645927669416459867370572981525370218967533321 : Int) * (13405363840240895970841 : Int) * (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 : Int) = (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961 : Int) * 906266113176376000253613157392298206739972860452790642414956555240015625 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP3 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961) (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961 : Int) * 877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 = (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961 : Int) * 877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP3 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 3 q11EdgeS002G003082P03LogP3 q11EdgeS002G003082P03LogP4 q11EdgeS002G003082P03LogP3_exact hBridge19
theorem q11EdgeS002G003082P03LogP5_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P03LogP5 := by
  have hBridge1 : q11EdgeS002G003082P03LogP5 = N3.frac (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201) (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP4 = N3.frac (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961) (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32293448434598238926256113714815038777171008817530316734252259251331298645332021311892961 : Int) * (13405363840240895970841 : Int) * (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 : Int) = (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201 : Int) * 877016279659858337386154712667582842488268612630793971987020403882296137372064340560588000390625 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP4 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201) (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201 : Int) * 848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 = (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201 : Int) * 848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP4 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 4 q11EdgeS002G003082P03LogP4 q11EdgeS002G003082P03LogP5 q11EdgeS002G003082P03LogP4_exact hBridge19
theorem q11EdgeS002G003082P03LogP6_exact : (q11EdgeS002G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P03LogP6 := by
  have hBridge1 : q11EdgeS002G003082P03LogP6 = N3.frac (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041) (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625) := rfl
  have hBridge2 : q11EdgeS002G003082P03LogP5 = N3.frac (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201) (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625) := rfl
  have hBridge3 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hInt4 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge8 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge10 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge9.trans hBridge8
  have hInt11 : (848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (432905425921847198642170447831438937030428122869815737689670462675749989310921940297455826746643597299569150201 : Int) * (13405363840240895970841 : Int) * (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 : Int) = (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041 : Int) * 848710487576982465972833968224646339678761089259305992125368424081634886011267678946599049476118521920135158375009765625 * 967724895490133912768025 := rfl
  have hBridge15 : (q11EdgeS002G003082P03LogP5 * (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041) (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041 : Int) * 821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 = (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041 : Int) * 821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 := rfl
  have hBridge19 : (q11EdgeS002G003082P03LogP5 * (q11EdgeS002G003082P03LogY ^ 2)) = q11EdgeS002G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03LogY ^ 2) 5 q11EdgeS002G003082P03LogP5 q11EdgeS002G003082P03LogP6 q11EdgeS002G003082P03LogP5_exact hBridge19
def q11EdgeS002G003082P03LogPositive : QI := ⟨((1264224432711 : Rat) / 1099511627776), ((1264224432717 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P03LogPositive_exact : logPos q11EdgeS002G003082P03LogArgument q11EdgeS002G003082P03LogK = q11EdgeS002G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P03LogArgument q11EdgeS002G003082P03LogK q11EdgeS002G003082P03LogDown q11EdgeS002G003082P03LogUp q11EdgeS002G003082P03LogY q11EdgeS002G003082P03LogH0 q11EdgeS002G003082P03LogP6 q11EdgeS002G003082P03LogPositive
    q11EdgeS002G003082P03LogDown_exact q11EdgeS002G003082P03LogUp_exact q11EdgeS002G003082P03LogY_exact q11EdgeS002G003082P03LogH0_exact q11EdgeS002G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03LogDown = N3.frac (433974278917) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G003082P03LogUp = N3.frac (867948557835) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P03LogY = N3.frac (-115781534971) (983730092805) := rfl
  have hBridge7 : q11EdgeS002G003082P03LogH0 = N3.frac (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732) (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125) := rfl
  have hBridge8 : q11EdgeS002G003082P03LogP6 = N3.frac (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041) (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433974278917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433974278916 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983730092805 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983730092804 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115781534971 : Int) * 1 < (0 : Int) * 983730092805 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115781534970 rfl
  have hBridge16 : q11EdgeS002G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P03LogY) = N3.frac (115781534971) (983730092805) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115781534971) (983730092805))
  have hInt18 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115781534971 : Int) * (65654996538276204368618463164316456399419593522103986436641296925121680647552511629691415803019263576025401425693640588732 : Int) * (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) = (-7601636277717310296162341567815581115920196411482087767112493995718770636324895050812000860735776913114251532353261505756579086546772 : Int) * 983730092805 * 65350707543427649879908215553297768155264603872966561393653368654285886222867611278888126809661126187850407194875751953125 := rfl
  have hBridge22 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0) = N3.frac (-7601636277717310296162341567815581115920196411482087767112493995718770636324895050812000860735776913114251532353261505756579086546772) (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7601636277717310296162341567815581115920196411482087767112493995718770636324895050812000860735776913114251532353261505756579086546772 : Int) * (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) = (-15203272555434620592324683135631162231840392822964175534224987991437541272649790101624001721471553826228503064706523011513158173093544 : Int) * 1 * 64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) = N3.frac (-15203272555434620592324683135631162231840392822964175534224987991437541272649790101624001721471553826228503064706523011513158173093544) (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (807955495895657959522192186771411024323331309031051052969458953244066328946567019062857157913402892601144170923706158542280279690744541872394235938720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115781534971 : Int) * (5803254742896814275542828808785139768629492363896058965704627059055102312072655943789003097279483982313610937593710488188683245289041 : Int) * (807955495895657959522192186771411024323331309031051052969458953244066328946567019062857157913402892601144170923706158542280279690744541872394235938720703125 : Int) = (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 983730092805 * 821318267891815953383766514176613172478978822562513520026218298934542096232083781367165612651437091970891251222534220604222638849951250244140625 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) = N3.frac (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811) (807955495895657959522192186771411024323331309031051052969458953244066328946567019062857157913402892601144170923706158542280279690744541872394235938720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983730092805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115781534971 : Int) * (-115781534971 : Int) * (967724895490133912768025 : Int) = (13405363840240895970841 : Int) * 983730092805 * 983730092805 := rfl
  have hBridge37 : (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) = N3.frac (13405363840240895970841) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P03LogY ^ 2) = (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogY) := pow_two q11EdgeS002G003082P03LogY
  have hBridge39 : (q11EdgeS002G003082P03LogY ^ 2) = N3.frac (13405363840240895970841) (967724895490133912768025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 967724895490133912768025 - (13405363840240895970841 : Int) * 1) * (967724895490133912768025 : Int) = (954319531649893016797184 : Int) * 1 * 967724895490133912768025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2)) = N3.frac (954319531649893016797184) (967724895490133912768025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (807955495895657959522192186771411024323331309031051052969458953244066328946567019062857157913402892601144170923706158542280279690744541872394235938720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (967724895490133912768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (796763330188566281492350729018614621569294052975426664951634216362931648655248254962002679186624186223801207861888998614064013453823103025859788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (954319531649893016797184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 967724895490133912768025 * (796763330188566281492350729018614621569294052975426664951634216362931648655248254962002679186624186223801207861888998614064013453823103025859788800000000000 : Int) = (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 807955495895657959522192186771411024323331309031051052969458953244066328946567019062857157913402892601144170923706158542280279690744541872394235938720703125 * (954319531649893016797184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))) = N3.frac (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811) (796763330188566281492350729018614621569294052975426664951634216362931648655248254962002679186624186223801207861888998614064013453823103025859788800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (796763330188566281492350729018614621569294052975426664951634216362931648655248254962002679186624186223801207861888998614064013453823103025859788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * (398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 : Int) = (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 1 * 796763330188566281492350729018614621569294052975426664951634216362931648655248254962002679186624186223801207861888998614064013453823103025859788800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2)))) = N3.frac (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811) (398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G003082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G003082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867948557835 : Int) * 549755813888 - (433974278917 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867948557834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433974278917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (867948557834 : Int) = (1 : Int) * 1099511627776 * (433974278917 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) / q11EdgeS002G003082P03LogDown) = N3.frac (1) (867948557834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15203272555434620592324683135631162231840392822964175534224987991437541272649790101624001721471553826228503064706523011513158173093544 : Int) * 398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 - (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625) * (6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000 : Int) = (-1450877994475151339133336288995911861242109416444856613709800978591987686909718270372968333211123837715935415721385058458353841061573325520285757556596891299 : Int) * 64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 * 398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) = N3.frac (-1450877994475151339133336288995911861242109416444856613709800978591987686909718270372968333211123837715935415721385058458353841061573325520285757556596891299) (6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1450877994475151339133336288995911861242109416444856613709800978591987686909718270372968333211123837715935415721385058458353841061573325520285757556596891299 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000) * (299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000 : Int) = (344440700502378602874182984701131396700515668120123669725949456599909368171251353015758305842769227665715204216426683138297501558483846158288689689214564430612489033 : Int) * 6135077642451960367491100613443332586083564207910785320127583465994573694645411563207420629737006233923269300536545289328292903594437893299120373760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogK : Rat) * L2.lo)) = N3.frac (344440700502378602874182984701131396700515668120123669725949456599909368171251353015758305842769227665715204216426683138297501558483846158288689689214564430612489033) (299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15203272555434620592324683135631162231840392822964175534224987991437541272649790101624001721471553826228503064706523011513158173093544 : Int) * 398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 + (671909741960329115888254063732622932146698418872409008946808367494501210561223169648657472352891889659077690260294289477867511610874871544552811 : Int) * 64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625) * (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) = (-2418129990757427531801596920377589393465241050224563837347551301860709981984812721812804432643241979279110575866475775997227961576091676937784685855041107867 : Int) * 64287457596568495584165155991127557891177822417284957870440358484281532815023226156609281723680548235374896933272163189291816259765625 * 398381665094283140746175364509307310784647026487713332475817108181465824327624127481001339593312093111900603930944499307032006726911551512929894400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) = N3.frac (-2418129990757427531801596920377589393465241050224563837347551301860709981984812721812804432643241979279110575866475775997227961576091676937784685855041107867) (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867948557834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2418129990757427531801596920377589393465241050224563837347551301860709981984812721812804432643241979279110575866475775997227961576091676937784685855041107867 : Int) * 867948557834 + (1 : Int) * 10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000) * (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) = (-2418129990745646730610332986495651910352936780259467070448234627336282071806316495103587341493458570670971548093791586445109577142377184853042951455041107867 : Int) * 10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 * 867948557834 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) / q11EdgeS002G003082P03LogDown)) = N3.frac (-2418129990745646730610332986495651910352936780259467070448234627336282071806316495103587341493458570670971548093791586445109577142377184853042951455041107867) (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2418129990745646730610332986495651910352936780259467070448234627336282071806316495103587341493458570670971548093791586445109577142377184853042951455041107867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000) * (99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000 : Int) = (114813566834578077598350816716513600914581550010029228395189977242385805250869323730558840809965060238177322761669964025577269942951973868959455360121669627349316669 : Int) * 10225129404086600612485167689072220976805940346517975533545972443324289491075685938679034382895010389872115500894242148880488172657396488831867289600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) / q11EdgeS002G003082P03LogDown)) + ((q11EdgeS002G003082P03LogK : Rat) * L2.hi)) = N3.frac (114813566834578077598350816716513600914581550010029228395189977242385805250869323730558840809965060238177322761669964025577269942951973868959455360121669627349316669) (99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264224432711 : Int) * 299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000 ≤ (344440700502378602874182984701131396700515668120123669725949456599909368171251353015758305842769227665715204216426683138297501558483846158288689689214564430612489033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95486562017218946765409170142300978517499311555262845442204809281624139645058484279489014378067162086355100314684124043307540821747157841583656029568421348778180608 rfl
  have hInt115 : (344440700502378602874182984701131396700515668120123669725949456599909368171251353015758305842769227665715204216426683138297501558483846158288689689214564430612489033 : Int) * 1099511627776 < ((1264224432711 : Int)+1) * 299564338010349627318901397140787723929861533589393814459354661425516293683857986484737335436377257515784633815261000455483051933322162758746112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204077775993130680553492226998486745412362222034130969017149852143892154038799502205248321058310095429429533500576876412175511111575004917162455970431578651221819391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogK : Rat) * L2.lo))) = N3.frac (1264224432711) 1099511627776 := root129_rdn_cert (1264224432711 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264224432717 : Int)-1) * 99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000 < (114813566834578077598350816716513600914581550010029228395189977242385805250869323730558840809965060238177322761669964025577269942951973868959455360121669627349316669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29398577640835612855505991032797227263994585066943726494817676549785904060038265005860766478683708770768164412599458989090690269818945463585185377746498893480198143 rfl
  have hInt119 : (114813566834578077598350816716513600914581550010029228395189977242385805250869323730558840809965060238177322761669964025577269942951973868959455360121669627349316669 : Int) * 1099511627776 ≤ (1264224432717 : Int) * 99854779336783209106300465713595907976620511196464604819784887141838764561285995494912445145459085838594877938420333485161017311107387586248704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70456201695947596250794474680798680712625926129520878324967210592052860501247730489051678666775377067826713525820874496070327041288442122663518622253501106519801856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) / q11EdgeS002G003082P03LogDown)) + ((q11EdgeS002G003082P03LogK : Rat) * L2.hi))) = N3.frac (1264224432717) 1099511627776 := root129_rup_cert (1264224432717 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P03LogPositive.lo = N3.frac (1264224432711) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082P03LogPositive.hi = N3.frac (1264224432717) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264224432711 : Int) * 1099511627776 = (1264224432711 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogK : Rat) * L2.lo))) = q11EdgeS002G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264224432717 : Int) * 1099511627776 = (1264224432717 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P03LogY * q11EdgeS002G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P03LogY) * q11EdgeS002G003082P03LogP6) / ((1 : Rat) - (q11EdgeS002G003082P03LogY ^ 2))))) + ((q11EdgeS002G003082P03LogUp - q11EdgeS002G003082P03LogDown) / q11EdgeS002G003082P03LogDown)) + ((q11EdgeS002G003082P03LogK : Rat) * L2.hi))) = q11EdgeS002G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P03LogValue : QI := ⟨((1264224432711 : Rat) / 1099511627776), ((1264224432717 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P03LogValue_exact : logI q11EdgeS002G003082P03LogArgument = q11EdgeS002G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P03LogArgument q11EdgeS002G003082P03LogK q11EdgeS002G003082P03LogPositive q11EdgeS002G003082P03LogValue q11EdgeS002G003082P03LogK_exact q11EdgeS002G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03LogArgument = N3.frac (310898933604743119243800847578119961229761) (98461190319421585363790169530004376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98461190319421585363790169530004376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98461190319421585363790169530004376562499 rfl
  have hInt7 : (0 : Int) * 98461190319421585363790169530004376562500 < (310898933604743119243800847578119961229761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310898933604743119243800847578119961229760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P03LogPositive.lo = N3.frac (1264224432711) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P03LogPositive.hi = N3.frac (1264224432717) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P03LogValue.lo = N3.frac (1264224432711) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P03LogValue.hi = N3.frac (1264224432717) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264224432711 : Int) * 1099511627776 = (1264224432711 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P03LogPositive.lo = q11EdgeS002G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264224432717 : Int) * 1099511627776 = (1264224432717 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P03LogPositive.hi = q11EdgeS002G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P03AtanMagnitude : Rat := ((185230388434659287477 : Rat) / 15298011518750000000)
def q11EdgeS002G003082P03AtanReduced : Rat := ((15298011518750000000 : Rat) / 185230388434659287477)
def q11EdgeS002G003082P03AtanRatio : Rat := ((15298011518750000000 : Rat) / 185230388434659287477)
def q11EdgeS002G003082P03AtanDown : Rat := ((22701919605 : Rat) / 274877906944)
def q11EdgeS002G003082P03AtanUp : Rat := ((90807678421 : Rat) / 1099511627776)
def q11EdgeS002G003082P03AtanIndex : Nat := 0
theorem q11EdgeS002G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P03AtanArgument = q11EdgeS002G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P03AtanArgument = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15298011518750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15298011518749999999 rfl
  have hInt5 : (0 : Int) * 15298011518750000000 ≤ (185230388434659287477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185230388434659287477 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P03AtanMagnitude = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hInt8 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185230388434659287477 : Int) * 15298011518750000000 = (185230388434659287477 : Int) * 15298011518750000000 := rfl
  have hBridge11 : q11EdgeS002G003082P03AtanArgument = q11EdgeS002G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P03AtanMagnitude = q11EdgeS002G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P03AtanMagnitude = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15298011518750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15298011518749999999 rfl
  have hInt5 : (1 : Int) * 15298011518750000000 < (185230388434659287477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169932376915909287476 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15298011518750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15298011518750000000 * (185230388434659287477 : Int) = (15298011518750000000 : Int) * 1 * (185230388434659287477 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P03AtanMagnitude) = N3.frac (15298011518750000000) (185230388434659287477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P03AtanReduced = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hInt14 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15298011518750000000 : Int) * 185230388434659287477 = (15298011518750000000 : Int) * 185230388434659287477 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P03AtanMagnitude) = q11EdgeS002G003082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P03AtanIndex_exact : atIdx q11EdgeS002G003082P03AtanReduced = q11EdgeS002G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P03AtanReduced = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (185230388434659287477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185230388434659287476 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15298011518750000000 : Int) * 8 < (1 : Int) * 185230388434659287477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62846296284659287476 rfl
  have hBridge13 : q11EdgeS002G003082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P03AtanIndex]
theorem q11EdgeS002G003082P03AtanRatio_exact : (q11EdgeS002G003082P03AtanReduced - (q11EdgeS002G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P03AtanReduced * ((q11EdgeS002G003082P03AtanIndex : Rat) / 4)) = q11EdgeS002G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P03AtanReduced = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15298011518750000000 : Int) * 1 - (0 : Int) * 185230388434659287477) * (185230388434659287477 : Int) = (15298011518750000000 : Int) * 185230388434659287477 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P03AtanReduced - ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (15298011518750000000) (185230388434659287477) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15298011518750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 185230388434659287477 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P03AtanReduced * ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P03AtanReduced * ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15298011518750000000 : Int) * 1 * (185230388434659287477 : Int) = (15298011518750000000 : Int) * 185230388434659287477 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P03AtanReduced - ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P03AtanReduced * ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15298011518750000000) (185230388434659287477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P03AtanRatio = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hInt35 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (185230388434659287477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15298011518750000000 : Int) * 185230388434659287477 = (15298011518750000000 : Int) * 185230388434659287477 := rfl
  have hBridge38 : ((q11EdgeS002G003082P03AtanReduced - ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P03AtanReduced * ((q11EdgeS002G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P03AtanDown_exact : rdn q11EdgeS002G003082P03AtanRatio = q11EdgeS002G003082P03AtanDown := by
  have hBridge1 : q11EdgeS002G003082P03AtanRatio = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hInt2 : 0 < (185230388434659287477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90807678420 : Int) * 185230388434659287477 ≤ (15298011518750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130582685322250853660 rfl
  have hInt4 : (15298011518750000000 : Int) * 1099511627776 < ((90807678420 : Int)+1) * 185230388434659287477 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54647703112408433816 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P03AtanRatio) = N3.frac (90807678420) 1099511627776 := root129_rdn_cert (90807678420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90807678420 : Int) * 274877906944 = (22701919605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P03AtanRatio) = q11EdgeS002G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P03AtanUp_exact : rup q11EdgeS002G003082P03AtanRatio = q11EdgeS002G003082P03AtanUp := by
  have hBridge1 : q11EdgeS002G003082P03AtanRatio = N3.frac (15298011518750000000) (185230388434659287477) := rfl
  have hInt2 : 0 < (185230388434659287477 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90807678421 : Int)-1) * 185230388434659287477 < (15298011518750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130582685322250853659 rfl
  have hInt4 : (15298011518750000000 : Int) * 1099511627776 ≤ (90807678421 : Int) * 185230388434659287477 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54647703112408433817 rfl
  have hBridge5 : (rup q11EdgeS002G003082P03AtanRatio) = N3.frac (90807678421) 1099511627776 := root129_rup_cert (90807678421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P03AtanUp = N3.frac (90807678421) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90807678421 : Int) * 1099511627776 = (90807678421 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P03AtanRatio) = q11EdgeS002G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P03AtanH0 : Rat := ((189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS002G003082P03AtanH1 : Rat := ((2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477 : Rat) / (231 * 2 ^ 304))
def q11EdgeS002G003082P03AtanH2 : Rat := ((33053682430602788352745470109660178914723558844789476878930298617275237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G003082P03AtanH3 : Rat := ((62467597624358850676945405016251585409643692631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G003082P03AtanH4 : Rat := ((826498106601290607406271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P03AtanP1 : Rat := ((515377153751883356025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G003082P03AtanP2 : Rat := ((265613610609392416397828374717416903800625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G003082P03AtanP3 : Rat := ((136891186633629711573810818571862943299343674769303502492515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G003082P03AtanP4 : Rat := ((70550590140957939623459898701435912390080877315406379272921141726375225569750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G003082P03AtanP5 : Rat := ((36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G003082P03AtanP6 : Rat := ((18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G003082P03AtanH6_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 6 0 = q11EdgeS002G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P03AtanH5_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 5 1 = q11EdgeS002G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-515377153751883356025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH6)) = q11EdgeS002G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 5 0 q11EdgeS002G003082P03AtanH6 q11EdgeS002G003082P03AtanH5 q11EdgeS002G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0bcf8626dc008e4d : q11EdgeS002G003082P03AtanH4 = N3.frac (826498106601290607406271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanH4_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 4 2 = q11EdgeS002G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH4 = N3.frac (826498106601290607406271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bcf8626dc008e4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-515377153751883356025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-515377153751883356025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH5) = N3.frac (-515377153751883356025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-515377153751883356025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826498106601290607406271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH5)) = N3.frac (826498106601290607406271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826498106601290607406271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826498106601290607406271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH5)) = q11EdgeS002G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 4 1 q11EdgeS002G003082P03AtanH5 q11EdgeS002G003082P03AtanH4 q11EdgeS002G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0815513ad76d9e64 : q11EdgeS002G003082P03AtanH3 = N3.frac (62467597624358850676945405016251585409643692631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanH3_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 3 3 = q11EdgeS002G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH3 = N3.frac (62467597624358850676945405016251585409643692631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0815513ad76d9e64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH4 = N3.frac (826498106601290607406271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bcf8626dc008e4d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-515377153751883356025 : Int) * (826498106601290607406271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-47328693529054869945596805646600084456736975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH4) = N3.frac (-47328693529054869945596805646600084456736975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-47328693529054869945596805646600084456736975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62467597624358850676945405016251585409643692631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH4)) = N3.frac (62467597624358850676945405016251585409643692631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62467597624358850676945405016251585409643692631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62467597624358850676945405016251585409643692631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH4)) = q11EdgeS002G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 3 2 q11EdgeS002G003082P03AtanH4 q11EdgeS002G003082P03AtanH3 q11EdgeS002G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9184b4656ec47d5f : q11EdgeS002G003082P03AtanH2 = N3.frac (33053682430602788352745470109660178914723558844789476878930298617275237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanH2_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 2 4 = q11EdgeS002G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH2 = N3.frac (33053682430602788352745470109660178914723558844789476878930298617275237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9184b4656ec47d5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH3 = N3.frac (62467597624358850676945405016251585409643692631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0815513ad76d9e64
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-515377153751883356025 : Int) * (62467597624358850676945405016251585409643692631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-32194372665359974856858495509601215039480616756101683557869841951775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH3) = N3.frac (-32194372665359974856858495509601215039480616756101683557869841951775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-32194372665359974856858495509601215039480616756101683557869841951775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33053682430602788352745470109660178914723558844789476878930298617275237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH3)) = N3.frac (33053682430602788352745470109660178914723558844789476878930298617275237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33053682430602788352745470109660178914723558844789476878930298617275237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33053682430602788352745470109660178914723558844789476878930298617275237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH3)) = q11EdgeS002G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 2 3 q11EdgeS002G003082P03AtanH3 q11EdgeS002G003082P03AtanH2 q11EdgeS002G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e83d896979338b4 : q11EdgeS002G003082P03AtanH1 = N3.frac (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanH1_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 1 5 = q11EdgeS002G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH1 = N3.frac (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e83d896979338b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH2 = N3.frac (33053682430602788352745470109660178914723558844789476878930298617275237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9184b4656ec47d5f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-515377153751883356025 : Int) * (33053682430602788352745470109660178914723558844789476878930298617275237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-3407022554420539762001144757829661279041695526831972237514861389429080759774516647337450585 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH2) = N3.frac (-3407022554420539762001144757829661279041695526831972237514861389429080759774516647337450585) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-3407022554420539762001144757829661279041695526831972237514861389429080759774516647337450585 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH2)) = N3.frac (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH2)) = q11EdgeS002G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 1 4 q11EdgeS002G003082P03AtanH2 q11EdgeS002G003082P03AtanH1 q11EdgeS002G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dfcbdbcebd81e43c : q11EdgeS002G003082P03AtanH0 = N3.frac (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanH0_exact : hsum (-q11EdgeS002G003082P03AtanDown ^ 2) 0 6 = q11EdgeS002G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge8 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (-515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P03AtanH0 = N3.frac (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfcbdbcebd81e43c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P03AtanH1 = N3.frac (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3e83d896979338b4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-515377153751883356025 : Int) * (2499407255180825238996721653846864910578283974415937544071180449436310519029107272075933215477 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-429379132413966975654422477072975505552201572916807469152849123087593889308904867518568553599619077222538743732975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH1) = N3.frac (-429379132413966975654422477072975505552201572916807469152849123087593889308904867518568553599619077222538743732975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-429379132413966975654422477072975505552201572916807469152849123087593889308904867518568553599619077222538743732975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH1)) = N3.frac (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P03AtanDown ^ 2)) * q11EdgeS002G003082P03AtanH1)) = q11EdgeS002G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P03AtanDown ^ 2) 0 5 q11EdgeS002G003082P03AtanH1 q11EdgeS002G003082P03AtanH0 q11EdgeS002G003082P03AtanH1_exact hBridge33
theorem q11EdgeS002G003082P03AtanP0_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca0f3e85df7b3134 : q11EdgeS002G003082P03AtanP1 = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP1_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP1 = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca0f3e85df7b3134
  have hBridge2 : q11EdgeS002G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP0 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (515377153751883356025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (515377153751883356025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP0 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 0 q11EdgeS002G003082P03AtanP0 q11EdgeS002G003082P03AtanP1 q11EdgeS002G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52289de00f5e5f84 : q11EdgeS002G003082P03AtanP2 = N3.frac (265613610609392416397828374717416903800625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP2_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP2 = N3.frac (265613610609392416397828374717416903800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52289de00f5e5f84
  have hBridge2 : q11EdgeS002G003082P03AtanP1 = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca0f3e85df7b3134
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (515377153751883356025 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (265613610609392416397828374717416903800625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP1 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (265613610609392416397828374717416903800625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265613610609392416397828374717416903800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (265613610609392416397828374717416903800625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP1 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 1 q11EdgeS002G003082P03AtanP1 q11EdgeS002G003082P03AtanP2 q11EdgeS002G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98e92f4459279152 : q11EdgeS002G003082P03AtanP3 = N3.frac (136891186633629711573810818571862943299343674769303502492515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP3_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP3 = N3.frac (136891186633629711573810818571862943299343674769303502492515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_98e92f4459279152
  have hBridge2 : q11EdgeS002G003082P03AtanP2 = N3.frac (265613610609392416397828374717416903800625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52289de00f5e5f84
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265613610609392416397828374717416903800625 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (136891186633629711573810818571862943299343674769303502492515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP2 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (136891186633629711573810818571862943299343674769303502492515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136891186633629711573810818571862943299343674769303502492515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (136891186633629711573810818571862943299343674769303502492515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP2 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 2 q11EdgeS002G003082P03AtanP2 q11EdgeS002G003082P03AtanP3 q11EdgeS002G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_29989dde2b22cadd : q11EdgeS002G003082P03AtanP4 = N3.frac (70550590140957939623459898701435912390080877315406379272921141726375225569750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP4_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP4 = N3.frac (70550590140957939623459898701435912390080877315406379272921141726375225569750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29989dde2b22cadd
  have hBridge2 : q11EdgeS002G003082P03AtanP3 = N3.frac (136891186633629711573810818571862943299343674769303502492515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_98e92f4459279152
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136891186633629711573810818571862943299343674769303502492515625 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (70550590140957939623459898701435912390080877315406379272921141726375225569750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP3 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (70550590140957939623459898701435912390080877315406379272921141726375225569750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70550590140957939623459898701435912390080877315406379272921141726375225569750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (70550590140957939623459898701435912390080877315406379272921141726375225569750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP3 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 3 q11EdgeS002G003082P03AtanP3 q11EdgeS002G003082P03AtanP4 q11EdgeS002G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8ea718f606322ab : q11EdgeS002G003082P03AtanP5 = N3.frac (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP5_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP5 = N3.frac (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8ea718f606322ab
  have hBridge2 : q11EdgeS002G003082P03AtanP4 = N3.frac (70550590140957939623459898701435912390080877315406379272921141726375225569750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_29989dde2b22cadd
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70550590140957939623459898701435912390080877315406379272921141726375225569750390625 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP4 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP4 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 4 q11EdgeS002G003082P03AtanP4 q11EdgeS002G003082P03AtanP5 q11EdgeS002G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7772199ad335872 : q11EdgeS002G003082P03AtanP6 = N3.frac (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanP6_exact : (q11EdgeS002G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P03AtanP6 = N3.frac (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7772199ad335872
  have hBridge2 : q11EdgeS002G003082P03AtanP5 = N3.frac (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8ea718f606322ab
  have hBridge3 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22701919605 : Int) * (22701919605 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (515377153751883356025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P03AtanDown ^ 2) = (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanDown) := pow_two q11EdgeS002G003082P03AtanDown
  have hBridge10 : (q11EdgeS002G003082P03AtanDown ^ 2) = N3.frac (515377153751883356025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36360162342362586100612388054870790997199481284868311744800348900866716210272426100750707049679697265625 : Int) * (515377153751883356025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P03AtanP5 * (q11EdgeS002G003082P03AtanDown ^ 2)) = N3.frac (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P03AtanP5 * (q11EdgeS002G003082P03AtanDown ^ 2)) = q11EdgeS002G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P03AtanDown ^ 2) 5 q11EdgeS002G003082P03AtanP5 q11EdgeS002G003082P03AtanP6 q11EdgeS002G003082P03AtanP5_exact hBridge19
def q11EdgeS002G003082P03AtanSeries : QI := ⟨((4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Rat) / (1001 * 2 ^ 494)), ((4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G003082P03AtanShifted : QI := ⟨((4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Rat) / (1001 * 2 ^ 494)), ((4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS002G003082P03AtanPositive : QI := ⟨((7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Rat) / (95462799072265625 * 2 ^ 494)), ((7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G003082P03AtanValue : QI := ⟨((818253386027 : Rat) / 549755813888), ((204563346507 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_62e1774ea4ea75fd : q11EdgeS002G003082P03AtanSeries.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38f8698c342c3e01 : q11EdgeS002G003082P03AtanSeries.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanSeries_exact : atser q11EdgeS002G003082P03AtanRatio = q11EdgeS002G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P03AtanRatio q11EdgeS002G003082P03AtanDown q11EdgeS002G003082P03AtanUp q11EdgeS002G003082P03AtanH0 q11EdgeS002G003082P03AtanP6 q11EdgeS002G003082P03AtanSeries
    q11EdgeS002G003082P03AtanDown_exact q11EdgeS002G003082P03AtanUp_exact q11EdgeS002G003082P03AtanH0_exact q11EdgeS002G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03AtanDown = N3.frac (22701919605) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082P03AtanUp = N3.frac (90807678421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P03AtanH0 = N3.frac (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfcbdbcebd81e43c
  have hBridge7 : q11EdgeS002G003082P03AtanP6 = N3.frac (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d7772199ad335872
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (22701919605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22701919605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (22701919605 : Int) * (189192775687734464233438458004868165931394043666198154620348312884844942136021421199912587798034037444159358459618577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (4295039183509746391615267826341685801598307524885889962190506696209135499262835278638258201218472695110865432558637574018502085 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) = N3.frac (4295039183509746391615267826341685801598307524885889962190506696209135499262835278638258201218472695110865432558637574018502085) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22701919605 : Int) * (18739196977963241805840390376976976685380571820392914851807631654791777108083738933608691878152198327064494447009140869140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) = N3.frac (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat)) = N3.frac (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((4295039183509746391615267826341685801598307524885889962190506696209135499262835278638258201218472695110865432558637574018502085 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) - ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat))) = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((4295039183509746391615267826341685801598307524885889962190506696209135499262835278638258201218472695110865432558637574018502085 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (425415743255980472121363561799946967647469120295488452477347342752536036922796436878592955547027662375033648585970448711350294189453125 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4218811809226225376733596694077984970656312951977527077430424985482288315745903962753239202406491748213529966157955287740003741501633222471523071571905 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) + ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat))) = N3.frac (4218811809226225376733596694077984970656312951977527077430424985482288315745903962753239202406491748213529966157955287740003741501633222471523071571905) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((90807678421 : Int) * 274877906944 - (22701919605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G003082P03AtanUp - q11EdgeS002G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((4218811809226225376733596694077984970656312951977527077430424985482288315745903962753239202406491748213529966157955287740003741501633222471523071571905 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) + ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P03AtanUp - q11EdgeS002G003082P03AtanDown)) = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P03AtanSeries.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62e1774ea4ea75fd
  have hBridge52 : q11EdgeS002G003082P03AtanSeries.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38f8698c342c3e01
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) - ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat))) = q11EdgeS002G003082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanH0) + ((q11EdgeS002G003082P03AtanDown * q11EdgeS002G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P03AtanUp - q11EdgeS002G003082P03AtanDown)) = q11EdgeS002G003082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a270b7d40a20b84d : q11EdgeS002G003082P03AtanShifted.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bcb391e2c8d5c32 : q11EdgeS002G003082P03AtanShifted.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanShifted_exact : atanS q11EdgeS002G003082P03AtanReduced = q11EdgeS002G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P03AtanReduced q11EdgeS002G003082P03AtanRatio q11EdgeS002G003082P03AtanIndex q11EdgeS002G003082P03AtanSeries q11EdgeS002G003082P03AtanShifted
    q11EdgeS002G003082P03AtanIndex_exact q11EdgeS002G003082P03AtanRatio_exact q11EdgeS002G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03AtanSeries.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_62e1774ea4ea75fd
  have hBridge5 : q11EdgeS002G003082P03AtanSeries.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_38f8698c342c3e01
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P03AtanSeries.lo) = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P03AtanSeries.hi) = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P03AtanShifted.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a270b7d40a20b84d
  have hBridge17 : q11EdgeS002G003082P03AtanShifted.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bcb391e2c8d5c32
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P03AtanSeries.lo) = q11EdgeS002G003082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P03AtanSeries.hi) = q11EdgeS002G003082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9eb6eb59ecab23b4 : q11EdgeS002G003082P03AtanPositive.lo = N3.frac (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d95a72c1fc169a8e : q11EdgeS002G003082P03AtanPositive.hi = N3.frac (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P03AtanPositive_exact : atanP q11EdgeS002G003082P03AtanMagnitude = q11EdgeS002G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P03AtanMagnitude q11EdgeS002G003082P03AtanReduced q11EdgeS002G003082P03AtanShifted q11EdgeS002G003082P03AtanPositive
    q11EdgeS002G003082P03AtanReduced_exact q11EdgeS002G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03AtanMagnitude = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15298011518750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15298011518749999999 rfl
  have hInt7 : (1 : Int) * 15298011518750000000 < (185230388434659287477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169932376915909287476 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P03AtanShifted.lo = N3.frac (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a270b7d40a20b84d
  have hBridge24 : q11EdgeS002G003082P03AtanShifted.hi = N3.frac (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bcb391e2c8d5c32
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (4218811809272789572766870453914136851084850074466358757561497329696161703866212438106935926966460851686456515222039977924187577924767183190258640893889 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P03AtanShifted.hi) = N3.frac (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (4218811809226159862709135273085278280667795760144509367185899480260606804255120072203553091755212444898375723897949532558121502052531674526217895790655 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P03AtanShifted.lo) = N3.frac (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P03AtanPositive.lo = N3.frac (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9eb6eb59ecab23b4
  have hBridge46 : q11EdgeS002G003082P03AtanPositive.hi = N3.frac (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d95a72c1fc169a8e
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P03AtanShifted.hi) = q11EdgeS002G003082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P03AtanShifted.lo) = q11EdgeS002G003082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P03AtanValue_exact : atanI q11EdgeS002G003082P03AtanArgument = q11EdgeS002G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P03AtanArgument q11EdgeS002G003082P03AtanMagnitude q11EdgeS002G003082P03AtanPositive q11EdgeS002G003082P03AtanValue
    q11EdgeS002G003082P03AtanMagnitude_exact q11EdgeS002G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03AtanArgument = N3.frac (185230388434659287477) (15298011518750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15298011518750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15298011518749999999 rfl
  have hInt7 : (0 : Int) * 15298011518750000000 ≤ (185230388434659287477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185230388434659287477 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P03AtanPositive.lo = N3.frac (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9eb6eb59ecab23b4
  have hBridge10 : q11EdgeS002G003082P03AtanPositive.hi = N3.frac (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d95a72c1fc169a8e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1636506772054 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1314400719688154960413492495728079150061298600077990217079013584294156868709927574116930109128597614280014560088965229120645952773794590831318045485709442032894738432 rfl
  have hInt13 : (7267248358127121638263632833010000336109597150645525997118840977788012088494576503976784944777206124928586135180097679551463389733565895639627934628451834832126869007 : Int) * 1099511627776 < ((1636506772054 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3568209122290451638981786921495295025023618182433941223561636597869901116537862091102486155194145296862152249368109817001765646687092242905551432914290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P03AtanPositive.lo) = N3.frac (1636506772054) 1099511627776 := root129_rdn_cert (1636506772054 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1636506772056 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1321270389901952334043412905215217490819240401028038206237976385792747760743665478551755831985067432412934696884144120468101500412641864220835078518469607343075098623 rfl
  have hInt17 : (7267248358131568593974399106099598661848068137949409571635737219399732788827804890490878896813892804920111453589351245235377241575673535414158673303478627704424497649 : Int) * 1099511627776 ≤ (1636506772056 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3561339452076654265351866512008156684265676381483893234402673796371310224504124186667660432337675478729232112572930925654310099048244969516034399881530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G003082P03AtanPositive.hi) = N3.frac (1636506772056) 1099511627776 := root129_rup_cert (1636506772056 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P03AtanValue.lo = N3.frac (818253386027) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082P03AtanValue.hi = N3.frac (204563346507) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636506772054 : Int) * 549755813888 = (818253386027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P03AtanPositive.lo) = q11EdgeS002G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636506772056 : Int) * 137438953472 = (204563346507 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P03AtanPositive.hi) = q11EdgeS002G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P03 : EV := ⟨⟨((-588376344951 : Rat) / 1099511627776), ((-36773521559 : Rat) / 68719476736)⟩, ⟨((1264224432711 : Rat) / 2199023255552), ((1264224432717 : Rat) / 2199023255552)⟩, ⟨((818253386027 : Rat) / 549755813888), ((204563346507 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G003082P03AtU_exact : edge q11EdgeS002G003082P03U q11EdgeS002G003082Y = q11EdgeS002G003082P03 := by
  refine q11Edge082_exact q11EdgeS002G003082P03U q11EdgeS002G003082Y q11EdgeS002G003082P03LogArgument q11EdgeS002G003082P03AtanArgument q11EdgeS002G003082P03LogValue q11EdgeS002G003082P03AtanValue q11EdgeS002G003082P03
    q11EdgeS002G003082P03LogArgument_exact q11EdgeS002G003082P03AtanArgument_exact q11EdgeS002G003082P03LogValue_exact q11EdgeS002G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P03U = N3.frac (555691165303977862431) (313785261475776751250) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (313785261475776751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313785261475776751249 rfl
  have hInt18 : (0 : Int) * 313785261475776751250 ≤ (555691165303977862431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555691165303977862431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P03LogValue.lo = N3.frac (1264224432711) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P03LogValue.hi = N3.frac (1264224432717) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264224432711 : Int) * (2199023255552 : Int) = (1264224432711 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) = N3.frac (1264224432711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264224432717 : Int) * (2199023255552 : Int) = (1264224432717 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) = N3.frac (1264224432717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P03AtanValue.lo = N3.frac (818253386027) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082P03AtanValue.hi = N3.frac (204563346507) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264224432711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934798822841 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934798822841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555691165303977862431 : Int) * (-934798822841 : Int) * (690021087234698159521729085440000 : Int) = (-519459447189302047735222238586471 : Int) * 313785261475776751250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-519459447189302047735222238586471) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (818253386027 : Int) * (2156315897608431748505403392 : Int) = (469411864676146361193984375 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.lo) = N3.frac (469411864676146361193984375) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-519459447189302047735222238586471 : Int) * 2156315897608431748505403392 + (469411864676146361193984375 : Int) * 690021087234698159521729085440000) * (690021087234698159521729085440000 : Int) = (-369247650492935212153147238586471 : Int) * 690021087234698159521729085440000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.lo)) = N3.frac (-369247650492935212153147238586471) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264224432717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934798822835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934798822835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313785261475776751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (138004217446939631904345817088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555691165303977862431 : Int) * (-934798822835 : Int) * (138004217446939631904345817088000 : Int) = (-103891889437193580148679674282377 : Int) * 313785261475776751250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-103891889437193580148679674282377) (138004217446939631904345817088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539078974402107937126350848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (204563346507 : Int) * (539078974402107937126350848 : Int) = (117352966169180009156484375 : Int) * 251028209180621401 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.hi) = N3.frac (117352966169180009156484375) (539078974402107937126350848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (138004217446939631904345817088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539078974402107937126350848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (138004217446939631904345817088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-103891889437193580148679674282377 : Int) * 539078974402107937126350848 + (117352966169180009156484375 : Int) * 138004217446939631904345817088000) * (138004217446939631904345817088000 : Int) = (-73849530097883497804619674282377 : Int) * 138004217446939631904345817088000 * 539078974402107937126350848 := rfl
  have hBridge77 : ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.hi)) = N3.frac (-73849530097883497804619674282377) (138004217446939631904345817088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690021087234698159521729085440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-588376344951 : Int) * 690021087234698159521729085440000 ≤ (-369247650492935212153147238586471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316103100506879455205025072021504 rfl
  have hInt80 : (-369247650492935212153147238586471 : Int) * 1099511627776 < ((-588376344951 : Int)+1) * 690021087234698159521729085440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373917986727818704316704013418495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.lo))) = N3.frac (-588376344951) 1099511627776 := root129_rdn_cert (-588376344951 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (138004217446939631904345817088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-588376344944 : Int)-1) * 138004217446939631904345817088000 < (-73849530097883497804619674282377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8750812376801236725703479656447 rfl
  have hInt84 : (-73849530097883497804619674282377 : Int) * 1099511627776 ≤ (-588376344944 : Int) * 138004217446939631904345817088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129253405070138395178642337431552 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.hi))) = N3.frac (-588376344944) 1099511627776 := root129_rup_cert (-588376344944 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P03.g.lo = N3.frac (-588376344951) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-588376344951 : Int) * 1099511627776 = (-588376344951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.lo))) = q11EdgeS002G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P03.g.hi = N3.frac (-36773521559) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-588376344944 : Int) * 68719476736 = (-36773521559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P03AtanValue.hi))) = q11EdgeS002G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P03.l.lo = N3.frac (1264224432711) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264224432711 : Int) * 2199023255552 = (1264224432711 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.lo) = q11EdgeS002G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P03.l.hi = N3.frac (1264224432717) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264224432717 : Int) * 2199023255552 = (1264224432717 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P03LogValue.hi) = q11EdgeS002G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P03.a.lo = N3.frac (818253386027) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818253386027 : Int) * 549755813888 = (818253386027 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082P03AtanValue.lo = q11EdgeS002G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P03.a.hi = N3.frac (204563346507) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204563346507 : Int) * 137438953472 = (204563346507 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G003082P03AtanValue.hi = q11EdgeS002G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P03_exact : edge (q11EdgeS002G003082X - pinnedEdge 3) q11EdgeS002G003082Y = q11EdgeS002G003082P03 := by
  rw [q11EdgeS002G003082P03U_exact]
  exact q11EdgeS002G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
